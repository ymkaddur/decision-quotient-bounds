/* Exact dominance and normalized expected temporal compiler. */
function temporalDominance(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},B=2;
let seed=0x5ca78b13;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const gcd=(a,b)=>{while(b){let c=a%b;a=b;b=c}return a};
function model(i){
 const n=2+rnd(2),H=3+rnd(2),R=3,cap=[H+1+rnd(3),H+1+rnd(3)],deadline=Array(H).fill(3),mu=Array.from({length:n},()=>1+rnd(4));
 const target=Array.from({length:H},(_,t)=>Array.from({length:2},(_,q)=>Array.from({length:n},(_,x)=>+(q===0?x*x+t>=n:x%2===0))));
 const trans=Array.from({length:H},(_,t)=>Array.from({length:2},(_,q)=>Array.from({length:R},(_,a)=>Array.from({length:n},(_,x)=>{
  const legal=a===2||rnd(9)!==0;
  let edges=Array.from({length:2},(_,z)=>({y:rnd(n),o:a===2?target[t][q][x]:rnd(2),c:rnd(5),r:[a===2?1:rnd(2),rnd(2)],lat:1+rnd(3)}));
  // Deliberate correlated branches: same hidden state/observation but
  // unequal spent resources and costs. These create dominance candidates.
  if(i%2===0){edges[1]={...edges[0],r:edges[0].r.map(v=>v+1),c:edges[0].c+1}}
  return {legal,edges}
 }))));
 return {n,H,R,cap,deadline,mu,target,trans}
}
function compile(M,mode,delta=1){
 const expect=mode.startsWith("expected"),full=mode.endsWith("full"),prune=mode==="robust-prune",memo=new Map();
 let calls=0,hits=0,expanded=0,dominated=0,merged=0,paths=0,peak=0,rounds=0;
 function reduce(P){
  if(full)return P;
  const D=new Map();
  for(let p of P){let k=[p.x,...p.r].join(","),z=D.get(k);
   if(!z)D.set(k,{...p});
   else{z.h=Math.max(z.h,p.h);z.m+=p.m;merged++}
  }
  let S=[...D.values()];if(prune){let n=S.length;S=S.filter(p=>!S.some(q=>q!==p&&q.x===p.x&&q.h>=p.h&&q.r.every((v,i)=>v>=p.r[i])));dominated+=n-S.length}
  return S.sort((a,b)=>a.x-b.x||a.r[0]-b.r[0]||a.r[1]-b.r[1])
 }
 function V(t,q,S){
  calls++;S=reduce(S);peak=Math.max(peak,S.length);
  let shift=0,scale=1;
  if(!expect&&!full){
   if(delta>1)S=S.map(p=>{let h=Math.ceil(p.h/delta)*delta;rounds+=+(h!==p.h);return {...p,h}});
   shift=Math.max(...S.map(p=>p.h));S=S.map(p=>({...p,h:p.h-shift}))
  }
  if(expect&&!full){scale=S.reduce((g,p)=>gcd(g,p.m),0);A(scale>0,"mass");S=S.map(p=>({...p,m:p.m/scale}))}
  const out=(r)=>({v:expect?r.v*scale:r.v+shift,policy:r.policy});
  if(t===M.H)return out({v:expect?0:Math.max(...S.map(p=>p.h)),policy:{done:true}});
  let k=t+"|"+q+"|"+S.map(p=>[p.x,...p.r,expect?p.m:p.h].join(",")).join(";");
  if(!full&&memo.has(k)){hits++;return out(memo.get(k))}
  expanded++;
  let best=Infinity,policy=null;
  for(let a=0;a<M.R;a++){
   let G=new Map(),ok=true,imm=0;
   outer:for(let p of S){
    let tr=M.trans[t][q][a][p.x],f=M.target[t][q][p.x];if(!tr.legal){ok=false;break}
    for(let z of tr.edges){let r=p.r.map((v,j)=>v+z.r[j]);if(z.lat>M.deadline[t]||r.some((v,j)=>v>M.cap[j])){ok=false;break outer}
     if(!G.has(z.o))G.set(z.o,{out:f,P:[]});let g=G.get(z.o);if(g.out!==f){ok=false;break outer}
     g.P.push({x:z.y,r,h:p.h+z.c,m:p.m});if(expect)imm+=p.m*z.c*B**(M.H-t-1)
    }
   }
   if(!ok)continue;let v=expect?imm:-Infinity,child={};
   for(let [o,g] of G){let r=V(t+1,g.out,g.P);if(!Number.isFinite(r.v)){ok=false;break}v=expect?v+r.v:Math.max(v,r.v);child[o]={out:g.out,policy:r.policy}}
   if(ok&&v<best){best=v;policy={a,child}}
  }
  let r={v:best,policy};if(!full)memo.set(k,r);return out(r)
 }
 const P=M.mu.map((m,x)=>({x,r:[0,0],h:0,m})),r=V(0,0,P);
 // Separate path replay: do not use reduction, rounding or memo.
 function replay(t,q,P,policy){
  if(t===M.H){paths+=P.length;return {w:Math.max(...P.map(p=>p.h)),e:P.reduce((s,p)=>s+p.m*p.h,0)}}
  const a=policy.a,G=new Map();
  for(let p of P){let tr=M.trans[t][q][a][p.x],f=M.target[t][q][p.x];A(tr.legal,"legal");
   for(let z of tr.edges){let r=p.r.map((v,j)=>v+z.r[j]);A(r.every((v,j)=>v<=M.cap[j])&&z.lat<=M.deadline[t],"caps");A(policy.child[z.o]&&policy.child[z.o].out===f,"protected output");
    if(!G.has(z.o))G.set(z.o,[]);G.get(z.o).push({x:z.y,r,h:p.h+z.c,m:p.m})
   }
  }
  let w=-Infinity,e=0;for(let [o,Q] of G){let b=policy.child[o],v=replay(t+1,b.out,Q,b.policy);w=Math.max(w,v.w);e+=v.e}return {w,e}
 }
 let check=null;if(r.policy){check=replay(0,0,P,r.policy);A(expect?check.e===r.v:check.w<=r.v,"replay")}
 return {value:Number.isFinite(r.v)?r.v:null,calls,hits,expanded,dominated,merged,peak,rounds,paths,check}
}
let totals={},feasible=0,infeasible=0,regrets=0,maxRegret=0,strictReduction=0,witness=null,results=[];
for(let i=0;i<200;i++){
 let M=model(i),a=compile(M,"robust-full"),b=compile(M,"robust-prune"),c=compile(M,"robust"),e=compile(M,"expected-full"),f=compile(M,"expected"),q=compile(M,"robust-prune",3);
 A(a.value===b.value&&a.value===c.value&&e.value===f.value,"exact optimum");
 A((a.value===null)===(e.value===null)&&(a.value===null)===(q.value===null),"feasible");
 if(a.value!==null){feasible++;A(q.value>=a.value&&q.value<=a.value+2*M.H,"rounding bound");let reg=q.check.w-a.value;A(reg>=0&&reg<=2*M.H,"policy regret");regrets+=+(reg>0);maxRegret=Math.max(maxRegret,reg)}else infeasible++;
 strictReduction+=+(b.expanded<c.expanded);
 for(let [k,r] of Object.entries({full:a,prune:b,merge:c,expectedFull:e,expected:f,rounded:q})){if(!totals[k])totals[k]={};for(let k0 of ["calls","hits","expanded","dominated","merged","paths","rounds"])totals[k][k0]=(totals[k][k0]||0)+r[k0];totals[k].peak=Math.max(totals[k].peak||0,r.peak)}
 if(!witness&&b.value!==null&&b.dominated>0&&b.peak<c.peak)witness={M,a,b,c,e,f,q};
 results.push({i,H:M.H,v:a.value,e:e.value,den:M.mu.reduce((s,x)=>s+x,0)*B**M.H,rounded:q.value,regret:q.check?q.check.w-a.value:null,states:[a.expanded,b.expanded,c.expanded,e.expanded,f.expanded]})
}
return {scope:"Synthetic adaptive stochastic two-outcome macro-actions. Objective additive and independent of hard resource counters; counters hidden, future law/output depends on hidden x not counters, legality monotone upper caps. Exact minimax dominance on equal x with larger spent counters and cost; exact expected remaining-cost mass normalization, no pruning positive mass; conservative upward cost rounding, exact feasibility. Explicit histories reference and independent policy replay. No physical timing or actual model.",cases:200,feasible,infeasible,totals,strictReduction,regrets,maxRegret,witness,results}
}
console.log(JSON.stringify(temporalDominance(),null,2));
