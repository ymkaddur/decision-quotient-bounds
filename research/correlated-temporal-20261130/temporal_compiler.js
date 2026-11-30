/* Correlated resource and loss profile compiler. */
function temporalCompiler(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},B=2;
let seed=0x9fe5a12b;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function model(){
 const n=3+rnd(2),H=3+rnd(2),R=3,cap=[4+rnd(5),2+rnd(4)],deadline=Array.from({length:H},()=>2+rnd(4)),mu=Array.from({length:n},()=>1+rnd(3));
 const target=Array.from({length:H},(_,t)=>Array.from({length:2},(_,q)=>Array.from({length:n},(_,x)=>+(q===0?x*x+t>=n:x%2===0))));
 const trans=Array.from({length:H},(_,t)=>Array.from({length:2},(_,q)=>Array.from({length:R},(_,a)=>Array.from({length:n},(_,x)=>{
  const version=(x+t)%3,valid=a===2||a===0||version!==0,legal=valid&&(a===2||rnd(8)!==0);
  return {legal,edges:Array.from({length:B},(_,z)=>({y:rnd(n),o:a===2?target[t][q][x]:rnd(2),c:1+rnd(6),r:[a===2?2:1,a===1?1:rnd(2)],lat:a===2?2+rnd(2):1+rnd(3)}))}
 }))));
 return {n,H,R,cap,deadline,mu,target,trans}
}
function compile(M,mode,delta=1){
 const expect=mode==="expected"||mode==="expected-path",full=mode.endsWith("path"),memo=new Map();
 let nodes=0,hits=0,transitions=0,maxLabels=0,paths=0,rounds=0;
 function project(P){
  const D=new Map();
  for(let p of P){let k=[p.x,...p.r].join(","),z=D.get(k);
   if(!z)D.set(k,{x:p.x,r:p.r,h:p.h,m:p.m,s:p.s});
   else{z.h=Math.max(z.h,p.h);z.m+=p.m;z.s+=p.s}
  }
  return [...D.values()].sort((a,b)=>a.x-b.x||a.r[0]-b.r[0]||a.r[1]-b.r[1])
 }
 function group(t,q,S,a){
  const G=new Map(),F=M.target[t][q];
  for(let p of S){let tr=M.trans[t][q][a][p.x];if(!tr.legal)return null;
   for(let z of tr.edges){let r=p.r.map((v,j)=>v+z.r[j]);if(z.lat>M.deadline[t]||r.some((v,j)=>v>M.cap[j]))return null;
    if(!G.has(z.o))G.set(z.o,{out:F[p.x],P:[]});let g=G.get(z.o);if(g.out!==F[p.x])return null;
    g.P.push({x:z.y,r,h:p.h+z.c,m:p.m,s:p.s+p.m*z.c});transitions++
   }
  }
  return [...G.entries()].map(([o,g])=>({o,out:g.out,S:full?g.P:project(g.P)}))
 }
 function V(t,q,S){
  nodes++;maxLabels=Math.max(maxLabels,S.length);let shift=0;
  if(!expect&&!full){
   if(delta>1){S=S.map(p=>{let h=Math.ceil(p.h/delta)*delta;rounds+=+(h!==p.h);return {...p,h}})}
   shift=Math.max(...S.map(p=>p.h));S=S.map(p=>({...p,h:p.h-shift}))
  }
  if(t===M.H)return {v:expect?S.reduce((a,p)=>a+p.s,0):shift+Math.max(...S.map(p=>p.h)),policy:{done:true}};
  const k=t+"|"+q+"|"+S.map(p=>[p.x,...p.r,...(expect?[p.m,p.s]:[p.h])].join(",")).join(";");
  if(!full&&memo.has(k)){hits++;let r=memo.get(k);return {v:r.v+shift,policy:r.policy}}
  let best=Infinity,policy=null;
  for(let a=0;a<M.R;a++){
   let G=group(t,q,S,a);if(!G)continue;let v=expect?0:-Infinity,child={},ok=true;
   for(let g of G){let r=V(t+1,g.out,g.S);if(!Number.isFinite(r.v)){ok=false;break}
    v=expect?v+r.v:Math.max(v,r.v);child[g.o]={out:g.out,policy:r.policy}
   }
   if(ok&&v<best){best=v;policy={a,child}}
  }
  if(!full)memo.set(k,{v:best,policy});return {v:best+shift,policy}
 }
 const P=M.mu.map((m,x)=>({x,r:[0,0],h:0,m,s:0})),r=V(0,0,P);
 // Independent replay of compiled policy with actual hidden paths.
 function replay(t,q,P,policy){
  if(t===M.H){paths+=P.length;return {w:Math.max(...P.map(p=>p.h)),e:P.reduce((a,p)=>a+p.s,0)}}
  const a=policy.a,G=new Map();
  for(let p of P){const tr=M.trans[t][q][a][p.x],out=M.target[t][q][p.x];A(tr.legal,"policy illegal");
   for(let z of tr.edges){let r=p.r.map((v,j)=>v+z.r[j]);A(r.every((v,j)=>v<=M.cap[j])&&z.lat<=M.deadline[t],"resource cap");let b=policy.child[z.o];A(b&&b.out===out,"protected output");
    if(!G.has(z.o))G.set(z.o,[]);G.get(z.o).push({x:z.y,r,h:p.h+z.c,m:p.m,s:p.s+p.m*z.c})
   }
  }
  let w=-Infinity,e=0;for(let [o,Q] of G){let b=policy.child[o],v=replay(t+1,b.out,Q,b.policy);w=Math.max(w,v.w);e+=v.e}return {w,e}
 }
 let result=null;if(r.policy){result=replay(0,0,P,r.policy);A(expect?result.e===r.v:result.w<=r.v,"replay cost")}
 return {value:Number.isFinite(r.v)?r.v:null,replay:result,nodes,hits,transitions,maxLabels,rounds,paths,policy:r.policy}
}
let cases=0,feasible=0,infeasible=0,exactStates=0,fullStates=0,expectedStates=0,expectedFull=0,roundedStates=0,roundedDifferent=0,maxRegret=0,strictReduction=0,replayPaths=0,witness=null,all=[];
for(let i=0;i<140;i++){
 let M=model(),a=compile(M,"robust"),b=compile(M,"robust-path"),e=compile(M,"expected"),f=compile(M,"expected-path"),q=compile(M,"robust",3);
 A(a.value===b.value&&e.value===f.value,"exact posterior vs full path");A((a.value===null)===(e.value===null)&&(a.value===null)===(q.value===null),"feasibility");
 if(a.value!==null){
  feasible++;A(q.value>=a.value&&q.value<=a.value+2*M.H,"rounding bound");A(q.replay.w>=a.value&&q.replay.w<=q.value,"policy regret");
  let d=q.replay.w-a.value;maxRegret=Math.max(maxRegret,d);roundedDifferent+=+(d>0);if(!witness&&d>0)witness={M,exact:a.value,rounded:q.value,replay:q.replay.w,exactPolicy:a.policy,roundedPolicy:q.policy};
 }else infeasible++;
 exactStates+=a.nodes;fullStates+=b.nodes;expectedStates+=e.nodes;expectedFull+=f.nodes;roundedStates+=q.nodes;strictReduction+=+(a.nodes<b.nodes);replayPaths+=a.paths+e.paths+q.paths;cases++;
 all.push({i,H:M.H,robust:a.value,expectedNumerator:e.value,denominator:M.mu.reduce((s,v)=>s+v,0)*B**M.H,rounded:q.value,roundedReplay:q.replay?.w??null,states:[a.nodes,b.nodes,e.nodes,f.nodes,q.nodes]})
}
return {scope:"Finite guarded hidden-state macro compiler, single controller observes actual branch, adaptive request equals prior protected Boolean result. Each action has two equiprobable outcomes (worst-case all outcomes for minimax), hidden resource/versions in state, per-path read/write caps and stage deadlines. Exact correlated cost envelopes with normalization, exact expectation masses/weighted past costs, upward rounding with additive 2H bound. Independent full transcript reference and replay. No native timing, no bounded-tag synthesis or adversarial private multiagent requester.",cases,feasible,infeasible,exactStates,fullStates,expectedStates,expectedFull,roundedStates,roundedDifferent,maxRegret,strictReduction,replayPaths,witness,all}
}
console.log(JSON.stringify(temporalCompiler(),null,2));
