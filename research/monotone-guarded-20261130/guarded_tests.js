/* Exact guarded weighted-test closure and moment-order obstruction. */
function guardedTests(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},B=BigInt,abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){let c=a%b;a=b;b=c}return a}
function dot(a,b){return a.reduce((s,v,i)=>s+v*b[i],0n)}
function primitive(v){let g=v.reduce(gcd,0n);if(g===0n)return v;let z=v.map(x=>x/g);if(z.find(x=>x!==0n)<0n)z=z.map(x=>-x);return z}
function basis(rows){
 let Q=[];
 for(let row of rows){let v=row.slice();for(let {p,b} of Q)if(v[p]){let u=v[p],w=b[p];v=primitive(v.map((x,j)=>w*x-u*b[j]))}
  let p=v.findIndex(x=>x!==0n);if(p<0)continue;v=primitive(v);Q.push({p,b:v});Q.sort((a,b)=>a.p-b.p)
 }return Q
}
function evalrow(Q,z,v){
 let ops=[];v=v.slice();
 for(let i=0;i<Q.length;i++){let {p,b}=Q[i];if(v[p]){let u=v[p],w=b[p];v=v.map((x,j)=>w*x-u*b[j]);ops.push([u,w,z[i]])}}
 A(v.every(x=>x===0n),"outside test span");
 let s=0n;for(let i=ops.length-1;i>=0;i--){let [u,w,z]=ops[i],r=s+u*z;A(r%w===0n,"integer eval");s=r/w}return s
}
const D=4;
let seed=0x5ca78b13;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function model(coarse){
 const n=9,T=3,E=2,R=3,g=x=>coarse?Math.floor(x/3):x,gmax=coarse?2:8;
 const f=Array.from({length:T},(_,t)=>Array.from({length:E},(_,e)=>Array.from({length:n},(_,x)=>+(g(x)**2+e+t>=gmax+2))));
 const terminal=Array.from({length:n},(_,x)=>g(x)**2+(g(x)%2));
 const tr=Array.from({length:T},(_,t)=>Array.from({length:E},(_,e)=>Array.from({length:R},(_,a)=>{
  let w=Array.from({length:gmax+1},(_,r)=>({legal:a===2||r+a+t<=gmax+1,pr:1+rnd(3),cost:r%3,move:rnd(gmax+1)}));
  return Array.from({length:n},(_,x)=>{
   let r=g(x),p=w[r],next1=(r*r+t+e+a+p.move)%(gmax+1),next2=a===2?0:(r+a+1)%(gmax+1),yy=z=>coarse?3*z+(x%3):z;
   // Resource-dependent legality, probabilities, observations, and nonlinear transitions.
   // Fallback reveals protected result; cheap readers sometimes reveal only a bit.
   let o1=a===2?f[t][e][x]:((r+a+t)%2),o2=a===2?f[t][e][x]:(r>gmax/2?1:0);
   return {legal:p.legal,edges:[{y:yy(next1),o:o1,w:p.pr},{y:yy(next2),o:o2,w:D-p.pr}]}
  })
 })));
 return {n,T,E,R,f,terminal,tr,init:Array.from({length:n},()=>1+rnd(4)),coarse}
}
function compile(M){
 const {n,T,E,R}=M,ones=Array(n).fill(1n),values=[...new Set(M.terminal)].sort((a,b)=>a-b);
 const I=values.map(v=>M.terminal.map(x=>B(x===v)));
 const Q=Array(T+1),pull=(t,e,a,o,v)=>M.tr[t][e][a].map(z=>z.edges.reduce((s,k)=>s+(k.o===o?B(k.w)*v[k.y]:0n),0n));
 Q[T]=basis([ones,M.terminal.map(B),...I]);
 const tabs=[];
 for(let t=T-1;t>=0;t--){
  const L=[ones],row=[];
  for(let e=0;e<E;e++){let aa=[];for(let a=0;a<R;a++){
   let bad=M.tr[t][e][a].map(z=>B(!z.legal));L.push(bad);
   let O=[];for(let o=0;o<2;o++){
    let count=pull(t,e,a,o,ones),f0=M.tr[t][e][a].map((z,x)=>M.f[t][e][x]===0?z.edges.reduce((s,k)=>s+B(k.o===o?k.w:0),0n):0n);
    let next=Q[t+1].map(({b})=>pull(t,e,a,o,b));L.push(count,f0,...next);O.push({count,f0,next})
   }aa.push({bad,O})
  }row.push(aa)}
  tabs[t]=row;Q[t]=basis(L)
 }
 return {Q,tabs,ones,I,values}
}
function solve(M,compact){
 const {Q,tabs,ones,I,values}=compile(M);let nodes=0,trans=0,evals=0,memo=new Map(),hits=0;
 const vec=M.init.map(B), INF=null;
 function val(t,z,v){evals++;return evalrow(Q[t],z,v)}
 function recur(t,z){
  const k=t+":"+z.join(",");if(compact&&memo.has(k)){hits++;return memo.get(k)}nodes++;
  if(t===M.T){
   let E=compact?val(t,z,M.terminal.map(B)):dot(z,M.terminal.map(B)),W=-1;
   for(let i=0;i<values.length;i++)if((compact?val(t,z,I[i]):dot(z,I[i]))>0n)W=values[i];
   return [E,W]
  }
  let E=-1n,W=-1;
  for(let e=0;e<M.E;e++){
   let ee=INF,ww=Infinity;
   for(let a=0;a<M.R;a++){
    let groups=[],ok=true;
    if(compact){
     let tab=tabs[t][e][a];if(val(t,z,tab.bad)>0n)continue;
     for(let {count,f0,next} of tab.O){
      let m=val(t,z,count);if(m===0n)continue;let c=val(t,z,f0);if(c!==0n&&c!==m){ok=false;break}
      groups.push(next.map(v=>val(t,z,v)))
     }
    }else{
     let G=Array.from({length:2},()=>({w:Array(M.n).fill(0n),f:new Set()}));
     for(let x=0;x<M.n;x++)if(z[x]>0n){let t0=M.tr[t][e][a][x];if(!t0.legal){ok=false;break}
      for(let u of t0.edges){G[u.o].w[u.y]+=z[x]*B(u.w);G[u.o].f.add(M.f[t][e][x])}
     }
     if(G.some(g=>g.f.size>1))ok=false;groups=G.filter(g=>g.f.size).map(g=>g.w)
    }
    if(!ok||!groups.length)continue;
    let v=0n,w=-1;
    for(let g of groups){trans++;let c=recur(t+1,g);if(c[0]===INF){ok=false;break}v+=c[0];w=Math.max(w,c[1])}
    if(ok){if(ee===INF||v<ee)ee=v;ww=Math.min(ww,w)}
   }
   if(ee===INF)return [INF,Infinity];
   if(ee>E)E=ee;W=Math.max(W,ww)
  }
  let r=[E,W];if(compact)memo.set(k,r);return r
 }
 const start=compact?Q[0].map(({b})=>dot(vec,b)):vec,r=recur(0,start);
 return {expected:r[0]===null?null:r[0].toString(),worst:Number.isFinite(r[1])?r[1]:null,denominator:M.init.reduce((s,v)=>s+v,0)*D**M.T,nodes,trans,evals,hits,ranks:Q.map(q=>q.length)}
}
let cases=0,valid=0,strict=0,evals=0,nodes=0,refNodes=0,rankHist={},witness=null;
for(let i=0;i<100;i++){
 let M=model(i%2===0),a=solve(M,true),b=solve(M,false);A(a.expected===b.expected&&a.worst===b.worst,"belief value");
 cases++;valid+=+(a.worst!==null);strict+=+(a.ranks.some(v=>v<M.n));evals+=a.evals;nodes+=a.nodes;refNodes+=b.nodes;
 let key=a.ranks.join(",");rankHist[key]=(rankHist[key]||0)+1;
 if(!witness&&a.worst!==null&&a.ranks[0]<M.n)witness={a,b,M}
}
// Finite differences: exact rational probability p=j/(k+1), binomial
// even/odd distributions have equal moments through order k, unequal k+1.
function choose(n,k){let r=1n;for(let i=1;i<=k;i++)r=r*B(n-i+1)/B(i);return r}
let moments=[];
for(let k=0;k<=12;k++){let n=k+1,even=Array(n+1).fill(0n),odd=even.slice();for(let j=0;j<=n;j++)(j%2?odd:even)[j]=choose(n,j);
 let diffs=[];for(let l=0;l<=n;l++){let r=even.reduce((s,v,j)=>s+(v-odd[j])*B(j)**B(l),0n);if(l<n)A(r===0n,"moment cancellation");else A(r!==0n,"higher moment");diffs.push(r.toString())}
 moments.push({k,denominator:((2n**B(k))*B(n)**B(n)).toString(),probabilityNumeratorDifference:diffs[n]})
}
// Fixed finite grid and success probes p^j; Vandermonde rank min(n,H+1).
let rankChecks=0;for(let n=2;n<=12;n++)for(let H=0;H<=n+2;H++){
 let R=Array.from({length:H+1},(_,k)=>Array.from({length:n},(_,j)=>B(j)**B(k)));
 A(basis(R).length===Math.min(n,H+1),"Vandermonde");rankChecks++;
}
return {scope:"Finite guarded stochastic resource states; exact rational weighted test closure with arbitrary state-dependent probabilities/legality/observations and nonlinear state transitions, vs explicit full posterior. Terminal worst preserved by cost distribution indicators; robust-public requests and deterministic policies; not finite-bit minimality or physical timing.",cases,valid,strict,evals,nodes,refNodes,rankHist,witness:witness?{a:witness.a,b:witness.b}:null,moments,rankChecks};
}
console.log(JSON.stringify(guardedTests(),null,2));
