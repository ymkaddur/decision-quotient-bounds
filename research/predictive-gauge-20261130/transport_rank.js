/* Pre-write information rank and zero-error graph coloring. */
function transportRank(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},par=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return 0x6996>>(x&15)&1};
const span=R=>{let S=[0];for(let r of R)if(!S.includes(r))S=S.concat(S.map(x=>x^r));return S.sort((a,b)=>a-b)},rank=S=>Math.log2(S.length),inc=(a,b)=>a.every(x=>b.includes(x)),key=S=>S.join(",");
function spaces(n){let out=[[0]],seen=new Set(["0"]);for(let j=0;j<out.length;j++)for(let r=1;r<1<<n;r++)if(!out[j].includes(r)){let s=span([...out[j],r]),k=key(s);if(!seen.has(k)){seen.add(k);out.push(s)}}return out}
const all=Array.from({length:5},(_,i)=>spaces(i));
let seed=0x5ca78b13;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const obs=(R,x)=>R.map(r=>par(r&x)).join("");
function chromatic(P,W,E,T,n,k){
 // Encoder sees only P x. Compress producer observations into vertices.
 // An edge records two compatible histories with same receipt and different
 // protected target; current W must also be recoverable from code alone.
 let ids=new Map(),vertices=[],lookup=[];
 for(let x=0;x<1<<n;x++){let k=obs(P,x);if(!ids.has(k)){ids.set(k,vertices.length);vertices.push(x)}lookup[x]=ids.get(k)}
 const V=vertices.length,edge=Array(V).fill(0),table=new Map();let loop=false;
 function connect(i,j){if(i===j){loop=true;return}edge[i]|=1<<j;edge[j]|=1<<i}
 for(let i=0;i<1<<n;i++)for(let j=i+1;j<1<<n;j++)if(obs(W,i)!==obs(W,j))connect(lookup[i],lookup[j]);
 for(let x=0;x<1<<n;x++)for(let u=0;u<1<<k;u++){
  let z=x|(u<<n),e=obs(E,z),t=obs(T,z),v=lookup[x];if(!table.has(e))table.set(e,[]);
  for(let q of table.get(e))if(q.t!==t)connect(v,q.v);
  table.get(e).push({v,t})
 }
 if(loop)return {chi:null,vertices:V};
 let order=Array.from({length:V},(_,i)=>i).sort((a,b)=>edge[b].toString(2).replace(/0/g,"").length-edge[a].toString(2).replace(/0/g,"").length||a-b);
 function feasible(k){let c=Array(V).fill(-1);function go(i,used){if(i===V)return true;let v=order[i],m=0;for(let j=0;j<V;j++)if(edge[v]>>j&1&&c[j]>=0)m|=1<<c[j];
  for(let x=0;x<Math.min(k,used+1);x++)if(!(m>>x&1)){c[v]=x;if(go(i+1,Math.max(used,x+1)))return true;c[v]=-1}return false}return go(0,0)}
 let c=1;while(!feasible(c))c++;return {chi:c,vertices:V}
}
let cases=0,feasible=0,infeasible=0,checkedSpaces=0,colorChecks=0,producerVertices=0,strict=0,examples={};
for(let i=0;i<450;i++){
 let n=2+rnd(3),k=1+rnd(2),N=1<<(n+k),P=span(Array.from({length:1+rnd(n)},()=>rnd(1<<n))),W=span(Array.from({length:rnd(3)},()=>P[rnd(P.length)])),E=span(Array.from({length:rnd(n+k+1)},()=>rnd(N))),T=span(Array.from({length:1+rnd(3)},()=>rnd(N)));
 let possible=inc(T,span([...P,...E])),delta=rank(span([...W,...E,...T]))-rank(span([...W,...E])),min=Infinity,candidate=null;
 for(let S of all[n])if(inc(W,S)&&inc(S,P)){checkedSpaces++;if(inc(T,span([...S,...E]))&&rank(S)<min){min=rank(S);candidate=S}}
 A(possible===(min<Infinity),"feasible");if(possible){A(min===rank(W)+delta,"minimal rank");feasible++;strict+=+(min>rank(W));if(!examples.feasible&&delta>0)examples.feasible={n,k,P,W,E,T,delta,min,candidate}}
 else{infeasible++;if(!examples.infeasible)examples.infeasible={n,k,P,W,E,T,missing:T.find(x=>!span([...P,...E]).includes(x))}}
 if(n<=3){let c=chromatic(P,W,E,T,n,k);A(c.chi===(possible?2**min:null),"nonlinear color lower");colorChecks++;producerVertices+=c.vertices}
 cases++
}
// Explicit page complementarity and irrevocable early retention witness.
const J=(S,T,pages,price)=>{let b=Infinity;for(let m=0;m<1<<pages.length;m++)if(inc(T,span([...S,...pages.flatMap((p,i)=>m>>i&1?p:[])])))b=Math.min(b,price.reduce((s,v,i)=>s+(m>>i&1?v:0),0));return b};
let complement=[J([],span([3]),[[3]],[1]),J([1],span([3]),[[3]],[1]),J([2],span([3]),[[3]],[1]),J([1,2],span([3]),[[3]],[1])];A(complement.join()==="1,1,1,0","non-submodular marginal");
return {scope:"Minimum pre-write information over full finite-field domains (GF2 controls) with accessible producer Px, current exact Wx, joint writer receipt E(x,u), target T(x,u). Linear row-space minimum and exact nonlinear graph coloring on small producer domains. Unknown writer disturbance, no free old state; synthetic page complementarity.",cases,feasible,infeasible,checkedSpaces,colorChecks,producerVertices,strict,examples,complement}
}
console.log(JSON.stringify(transportRank(),null,2));
