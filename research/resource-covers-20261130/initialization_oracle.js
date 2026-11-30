/* Exact paid initialization with continuation cost. */
function initializationOracle(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},ix=(s,n)=>Array.from({length:n},(_,i)=>i).filter(i=>s>>i&1),subset=(a,b)=>(a&b)===a;
let seed=0x5ca78931;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function split(M,U,p){const a=new Map();for(let x of ix(U,M.n)){let z=M.read[p][x];a.set(z,(a.get(z)||0)|1<<x)}return [...a.entries()]}
function solve(M,U,kind,early=false){
 let memo=new Map(),nodes=0;const P=M.read.length,mass=U=>ix(U,M.n).reduce((s,w)=>s+M.mu[w],0);
 function V(U,paid){
  let key=U+":"+paid;if(memo.has(key))return memo.get(key);nodes++;
  let ws=ix(U,M.n),value=Infinity,plan=null;
  for(let k=0;k<M.cells.length;k++)if(subset(U,M.cells[k])){
   let v=kind==="expected"?ws.reduce((s,w)=>s+M.mu[w]*M.future[k][w],0):Math.max(...ws.map(w=>M.future[k][w]));
   if(v<value){value=v;plan={tag:k}}
  }
  if(!(early&&plan))for(let p=0;p<P;p++)if(!(paid>>p&1)){
   const ch=split(M,U,p).map(([z,S])=>({z,S,r:V(S,paid|1<<p)}));if(ch.some(c=>!c.r.plan))continue;
   let v=kind==="expected"?M.price[p]*mass(U)+ch.reduce((s,c)=>s+c.r.value,0):M.price[p]+Math.max(...ch.map(c=>c.r.value));
   if(v<value){value=v;plan={read:p,branches:Object.fromEntries(ch.map(c=>[c.z,c.r.plan]))}}
  }
  let r={value,plan};memo.set(key,r);return r
 }
 const r=V(U,0);
 if(!r.plan)return {value:null,nodes};
 let cost=ix(U,M.n).map(w=>{let C=0,p=0,t=r.plan;while(t.tag===undefined){A(!(p>>t.read&1),"repeat");p|=1<<t.read;C+=M.price[t.read];t=t.branches[M.read[t.read][w]];A(t,"branch")}A(M.cells[t.tag]>>w&1,"initial fiber");return [w,C+M.future[t.tag][w]]});
 let v=kind==="expected"?cost.reduce((s,[w,c])=>s+M.mu[w]*c,0):Math.max(...cost.map(x=>x[1]));A(v===r.value,"replay");
 return {...r,nodes,cost}
}
// Independent enumerate every initialization tree and each terminal tag,
// with no memoization or scalar pruning. Evaluate complete per-world vectors.
function independent(M,U){
 let count=0;
 function all(U,used){
  let ws=ix(U,M.n),R=[];
  for(let k=0;k<M.cells.length;k++)if(subset(U,M.cells[k])){let c=Array(M.n).fill(0);for(let w of ws)c[w]=M.future[k][w];R.push(c)}
  for(let p=0;p<M.read.length;p++)if(!(used>>p&1)){
   let B=split(M,U,p).map(([,S])=>[S,all(S,used|1<<p)]);if(B.some(x=>!x[1].length))continue;
   function combine(i,c){if(i===B.length){let d=c.slice();for(let w of ws)d[w]+=M.price[p];R.push(d);return}for(let v of B[i][1])combine(i+1,c.map((x,j)=>x+v[j]))}
   combine(0,Array(M.n).fill(0))
  }return R
 }
 let R=all(U,0),e=Infinity,m=Infinity;for(let v of R){count++;e=Math.min(e,v.reduce((s,x,i)=>s+x*M.mu[i],0));m=Math.min(m,Math.max(...v))}
 return {expected:Number.isFinite(e)?e:null,minimax:Number.isFinite(m)?m:null,count}
}
const W={n:3,cells:[3,6],read:[[0,0,1],[0,1,1]],price:[2,1],mu:[2,1,3],future:[[0,5,0],[0,0,0]]};
let a=solve(W,7,"expected"),b=solve(W,7,"minimax"),c=independent(W,7);A(a.value===c.expected&&b.value===c.minimax,"witness");
// It is already possible to initialize all worlds into cell 0. Extra read
// can select tag 1 on a subset and lower continuation costs.
const V={n:2,cells:[3,2],read:[[0,1]],price:[1],mu:[1,1],future:[[0,9],[0,0]]};
const v=solve(V,3,"minimax"),v0=solve(V,3,"minimax",true);A(v.value===1&&v0.value===9,"voluntary");
let cases=0,enumerated=0,expectedGaps=0,worstGaps=0,distinctPolicies=0,unfeasible=0;
for(let t=0;t<360;t++){
 const n=3+rnd(2),cells=Array.from({length:1+rnd(4)},()=>1+rnd((1<<n)-1));
 if(t%3===0)cells.push((1<<n)-1);
 const M={n,cells,read:Array.from({length:3},()=>Array.from({length:n},()=>rnd(2))),price:[1+rnd(4),1+rnd(4),1+rnd(4)],mu:Array.from({length:n},()=>1+rnd(4)),future:cells.map(()=>Array.from({length:n},()=>rnd(12)))},U=(1<<n)-1;
 let e=solve(M,U,"expected"),m=solve(M,U,"minimax"),r=independent(M,U),ee=solve(M,U,"expected",true),mm=solve(M,U,"minimax",true);
 A(e.value===r.expected&&m.value===r.minimax,"independent");enumerated+=r.count;
 unfeasible+=+(e.value===null);if(e.value!==null){expectedGaps+=+(ee.value!==null&&ee.value>e.value);worstGaps+=+(mm.value!==null&&mm.value>m.value);distinctPolicies+=+(JSON.stringify(e.plan)!==JSON.stringify(m.plan))}
 cases++
}
return {scope:"Exact paid initialization into a fixed closed-cover controller. Finite immutable worlds, fixed independent paid readers, prices independent of world, per-world continuation cost supplied from a fixed policy; expected and minimax initialization. Independent enumeration of complete cost vectors; no universal optimization of arbitrary stochastic games.",cases,enumerated,expectedGaps,worstGaps,distinctPolicies,unfeasible,witness:{model:W,expected:a,minimax:b},voluntary:{model:V,optimal:v,earliest:v0}};
}
console.log(JSON.stringify(initializationOracle(),null,2));
