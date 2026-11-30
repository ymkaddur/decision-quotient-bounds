/* Exact belief/resource envelopes vs full stochastic transcript enumeration. */
function beliefEnvelopes(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)};
let seed=0x6ab23c91;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const D=2, B=2;
function normalize(paths,n){
 const mass=Array(n).fill(0),upper=Array.from({length:n},()=>[-1,-1]);
 for(const p of paths){mass[p.x]+=p.m;for(let j=0;j<D;j++)upper[p.x][j]=Math.max(upper[p.x][j],p.c[j])}
 return {mass,upper}
}
function move(M,t,e,a,x){return M.trans[t][e][a][x]}
function exact(M,profile=true){
 let memo=new Map(),nodes=0,transitions=0,merges=0;
 function step(t,S,e,a){
  const groups=new Map();
  function offer(x,m,c,z){
   if(!z.legal||z.lat>M.dead[t])return false;
   let C=c.map((v,j)=>v+z.c[j]);if(C.some((v,j)=>v>M.cap[j]))return false;
   if(!groups.has(z.o))groups.set(z.o,{out:M.out[t][e][x],paths:[],mass:Array(M.n).fill(0),upper:Array.from({length:M.n},()=>[-1,-1]),immediate:0});
   const g=groups.get(z.o);if(g.out!==M.out[t][e][x])return false;
   if(profile){g.mass[z.y]+=m;for(let j=0;j<D;j++)g.upper[z.y][j]=Math.max(g.upper[z.y][j],C[j])}
   else g.paths.push({x:z.y,m,c:C});
   g.immediate+=m*z.c[0];transitions++;return true
  }
  if(profile){for(let x=0;x<M.n;x++)if(S.mass[x])for(let z of move(M,t,e,a,x))if(!offer(x,S.mass[x],S.upper[x],z))return null}
  else {for(let p of S)for(let z of move(M,t,e,a,p.x))if(!offer(p.x,p.m,p.c,z))return null}
  return [...groups.entries()].map(([o,g])=>({o,out:g.out,S:profile?{mass:g.mass,upper:g.upper}:g.paths,immediate:g.immediate}))
 }
 function V(t,S){
  const k=t+"|"+JSON.stringify(S);
  if(profile&&memo.has(k)){merges++;return memo.get(k)}nodes++;
  if(t===M.T){
   let u=profile?S.upper:normalize(S,M.n).upper;
   return {exp:0,worst:Math.max(...u.map(v=>v[0])),front:[[0,Math.max(...u.map(v=>v[0]))]]}
  }
  let exp=-Infinity,worst=-Infinity;
  // Each requester choice must be answered; optimize responses independently
  // for each public request; public observation then distinguishes branches.
  for(let e=0;e<M.E;e++){
   let bestE=Infinity,bestW=Infinity;
   for(let a=0;a<M.R;a++){
    let G=step(t,S,e,a);if(!G)continue;
    let v=0,w=0,ok=true;
    for(let g of G){let ch=V(t+1,g.S);if(ch.exp===Infinity){ok=false;break}
     v+=g.immediate*B**(M.T-t-1)+ch.exp;w=Math.max(w,ch.worst)
    }
    if(ok){bestE=Math.min(bestE,v);bestW=Math.min(bestW,w)}
   }
   exp=Math.max(exp,bestE);worst=Math.max(worst,bestW)
  }
  let r={exp,worst};if(profile)memo.set(k,r);return r
 }
 const P=M.init.map((p,x)=>({x,m:p,c:[0,0]})).filter(p=>p.m>0);
 let r=V(0,profile?normalize(P,M.n):P);
 return {expectedNumerator:Number.isFinite(r.exp)?r.exp:null,worst:Number.isFinite(r.worst)?r.worst:null,nodes,transitions,merges,denominator:M.init.reduce((s,x)=>s+x,0)*B**M.T}
}
function model(){
 const n=2+rnd(2),T=3,E=2,R=3,cap=[4+rnd(6),3+rnd(6)],dead=Array.from({length:T},()=>1+rnd(2)),init=Array.from({length:n},()=>1+rnd(3));
 const out=Array.from({length:T},()=>Array.from({length:E},()=>Array.from({length:n},()=>rnd(2))));
 const trans=Array.from({length:T},(_,t)=>Array.from({length:E},(_,e)=>Array.from({length:R},(_,a)=>Array.from({length:n},(_,x)=>Array.from({length:B},()=>({y:rnd(n),o:a===2?x:rnd(2),c:[1+rnd(3),rnd(3)],lat:a===2?1:1+rnd(2),legal:a===2||rnd(9)!==0}))))));
 return {n,T,E,R,cap,dead,init,out,trans}
}
let cases=0,valid=0,invalid=0,profileNodes=0,fullNodes=0,merges=0,transitions=0,strictReduction=0,witness=null;
for(let i=0;i<180;i++){
 let M=model(),a=exact(M),b=exact(M,false);A(a.expectedNumerator===b.expectedNumerator&&a.worst===b.worst,"full transcript mismatch");
 cases++;valid+=+(a.worst!==null);invalid+=+(a.worst===null);profileNodes+=a.nodes;fullNodes+=b.nodes;merges+=a.merges;transitions+=b.transitions;strictReduction+=+(a.nodes<b.nodes);
 if(!witness&&a.worst!==null&&a.nodes<b.nodes)witness={M,a,b}
}
// Directional resource caps: same coordinate maxima, different sum constraint.
const P=[[1,0],[0,1]],Q=[[1,1],[0,0]],mx=S=>[0,1].map(j=>Math.max(...S.map(v=>v[j])));
A(JSON.stringify(mx(P))===JSON.stringify(mx(Q))&&Math.max(...P.map(v=>v[0]+v[1]))!==Math.max(...Q.map(v=>v[0]+v[1])),"direction");
return {scope:"Finite public perfect-recall control with hidden Markov world, two equiprobable outcomes per action; robust per-path coordinate caps and latency, exact output per observation, adversary chooses public request. Weighted posterior mass and coordinate maxima per hidden state suffice for robust caps; robust expected and worst total first-resource optimized separately. Unpruned transcript reference shares only declared transition tables. Not finite-tag implementation or native measurements.",cases,valid,invalid,profileNodes,fullNodes,merges,transitions,strictReduction,witness,directionalCounterexample:{P,Q,coordinateMax:mx(P),sumMax:[1,2]}};
}
console.log(JSON.stringify(beliefEnvelopes(),null,2));
