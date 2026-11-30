/* Distributed private observations and exact one-way receipt synthesis. */
function distributedReceipts(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)};
let seed=0x9fe5a12b;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function partitions(n){
 let P=[];function go(a,k){if(a.length===n){P.push({a,k});return}for(let j=0;j<=k;j++)go(a.concat(j),Math.max(k,j+1))}
 go([],0);return P
}
function valid(W,p,q){let seen=new Map();for(let x of W){let z=[x.c,p[x.u],q[x.v]].join(":");if(seen.has(z)&&seen.get(z)!==x.f)return false;seen.set(z,x.f)}return true}
function conflicts(W,i){let E=[];for(let a of W)for(let b of W)if(a.c===b.c&&a.f!==b.f&&(i===0?a.v===b.v:a.u===b.u))E.push(i===0?[a.u,b.u]:[a.v,b.v]);return E}
function solve(W,n,m){
 let P=partitions(n),Q=partitions(m),F=[],pairs=0;
 const a=conflicts(W,0),b=conflicts(W,1),p=P.filter(x=>a.every(([u,v])=>x.a[u]!==x.a[v])),q=Q.filter(x=>b.every(([u,v])=>x.a[u]!==x.a[v]));
 for(let u of p)for(let v of q){pairs++;if(!valid(W,u.a,v.a))continue;
  if(F.some(w=>w.k<=u.k&&w.l<=v.k))continue;
  F=F.filter(w=>!(u.k<=w.k&&v.k<=w.l));F.push({k:u.k,l:v.k,p:u.a,q:v.a})
 }
 return {F,pairs,local:[p.length?Math.min(...p.map(x=>x.k)):null,q.length?Math.min(...q.map(x=>x.k)):null]}
}
function brute(W,n,m,k,l){
 for(let a=0;a<k**n;a++)for(let b=0;b<l**m;b++){
  let x=a,y=b,p=Array.from({length:n},()=>{let z=x%k;x=Math.floor(x/k);return z}),q=Array.from({length:m},()=>{let z=y%l;y=Math.floor(y/l);return z});if(valid(W,p,q))return true
 }return false
}
let cases=0,comparisons=0,pairs=0,impossible=0,localInsufficient=0,feedbackGaps=0,witness=null;
for(let t=0;t<400;t++){
 let n=2+rnd(3),m=2+rnd(3),W=Array.from({length:3+rnd(9)},()=>({c:rnd(3),u:rnd(n),v:rnd(m),f:rnd(2)})),r=solve(W,n,m);
 if(!r.F.length)impossible++;
 else if(r.local.every(x=>x!==null)&&!r.F.some(x=>x.k===r.local[0]&&x.l===r.local[1])){localInsufficient++;if(!witness)witness={W,r}}
 for(let k=1;k<=2;k++)for(let l=1;l<=2;l++){A(r.F.some(x=>x.k<=k&&x.l<=l)===brute(W,n,m,k,l),"independent maps");comparisons++}
 // If decoder side c is revealed to both producers, different maps may
 // be used per c; feedback itself is NOT charged here, this is a bound.
 let B=[...new Set(W.map(x=>x.c))].map(c=>solve(W.filter(x=>x.c===c),n,m).F);
 let oneWay=r.F.length?Math.min(...r.F.map(x=>Math.ceil(Math.log2(x.k))+Math.ceil(Math.log2(x.l)))):Infinity;
 let known=Infinity;for(let k=1;k<=n;k++)for(let l=1;l<=m;l++)if(B.every(F=>F.some(x=>x.k<=k&&x.l<=l)))known=Math.min(known,Math.ceil(Math.log2(k))+Math.ceil(Math.log2(l)));
 A(known<=oneWay,"side feedback");feedbackGaps+=+(known<oneWay);cases++;pairs+=r.pairs
}
const C5=[];for(let c=0;c<5;c++)C5.push({c,u:c,v:0,f:0},{c,u:(c+1)%5,v:0,f:1});const r=solve(C5,5,1);A(r.F.length===1&&r.F[0].k===3,"C5");
const synergy=[{c:0,u:0,v:0,f:0},{c:0,u:1,v:1,f:1}],s=solve(synergy,2,2);
A(s.local.join()==="1,1"&&!s.F.some(x=>x.k===1&&x.l===1),"joint conflict");
return {scope:"Deterministic simultaneous one-way producer messages from private local observations, decoder side info unavailable to senders unless explicitly disclosed. Exact global pair-conflict criterion and Pareto of message alphabet sizes; compare independent enumeration of actual maps. No multi-round optimum, authenticated transport or physical communication measurement.",cases,comparisons,pairs,impossible,localInsufficient,feedbackGaps,witness,C5:r.F,synergy:s.F}
}
console.log(JSON.stringify(distributedReceipts(),null,2));
