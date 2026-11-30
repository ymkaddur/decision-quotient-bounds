/* Rank-bounded common-success obstructions with prices. */
function economicHelly(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},pop=x=>{let s=0;for(;x;x&=x-1)s++;return s},abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){let c=a%b;a=b;b=c}return a}
function rank(rows){let B=[];for(let row of rows){let v=row.map(BigInt);for(let {p,b} of B)if(v[p]){let u=v[p],w=b[p];v=v.map((x,j)=>w*x-u*b[j]);let g=v.reduce(gcd,0n);if(g>1n)v=v.map(x=>x/g)}let p=v.findIndex(x=>x!==0n);if(p>=0){B.push({p,b:v});B.sort((a,b)=>a.p-b.p)}}return B.length}
let seed=0x5ca78b13;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>8)%n}
let cases=0,thresholds=0,conflicts=0,largeConflicts=0,groupChecks=0,subsetChecks=0,strictRank=0,sharp=[];
function test(M,price){
 const n=M.length,m=price.length,N=1<<n,r=rank(M),best=Array(N).fill(Infinity);
 for(let s=1;s<N;s++)for(let j=0;j<m;j++)if(M.every((row,i)=>!(s>>i&1)||row[j]))best[s]=Math.min(best[s],price[j]);
 for(let cap of [-1,...new Set(price)]){
  let J=Array.from({length:m},(_,j)=>j).filter(j=>price[j]<=cap),rho=rank(M.map(row=>J.map(j=>row[j]))),k=Math.max(1,rho);
  for(let s=1;s<N;s++)if(best[s]>cap){
   let X=Array.from({length:n},(_,i)=>i).filter(i=>s>>i&1);
   if(X.length>1&&X.some(i=>best[s^(1<<i)]>cap))continue;
   A(X.length<=k,"Helly rank");
   conflicts++;
   if(X.length>1){
    let W=X.map(i=>J.find(j=>X.every(x=>x===i?!M[x][j]:!!M[x][j])));
    A(W.every(j=>j!==undefined)&&new Set(W).size===X.length,"minimal conflict witnesses");
    A(rank(X.map(i=>W.map(j=>M[i][j])))===X.length,"J-I invertible");largeConflicts++
   }
  }
  thresholds++;
 }
 for(let s=1;s<N;s++){
  let v=-Infinity,found=false;
  for(let u=s;u;u=(u-1)&s)if(pop(u)<=Math.max(1,r)){v=Math.max(v,best[u]);found=true;subsetChecks++}
  A(found&&v===best[s],"economic Helly");groupChecks++;
 }
 strictRank+=+(r<n);
 return {r,biggest:Math.max(...Array.from({length:N-1},(_,i)=>i+1).filter(s=>best[s]===Infinity&&Array.from({length:n},(_,i)=>i).every(i=>!(s>>i&1)||pop(s)===1||best[s^(1<<i)]!==Infinity)).map(pop),0)}
}
for(let t=0;t<200;t++){let n=2+rnd(6),m=1+rnd(9),M=Array.from({length:n},()=>Array.from({length:m},()=>rnd(2))),price=Array.from({length:m},()=>rnd(6));test(M,price);cases++}
for(let n=2;n<=8;n++){let M=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Number(i!==j))),q=test(M,Array(n).fill(1));A(q.r===n&&q.biggest===n,"sharp");sharp.push({n,...q})}
return {scope:"Rank-bounded minimal incompatible groups and exact economic Helly identity for Boolean success incidence and fixed world-independent prices. All subsets and cost thresholds on 200 random small matrices and sharp complement-identity family n2..8. No communication-complexity or learned-model claim.",cases,thresholds,conflicts,largeConflicts,groupChecks,subsetChecks,strictRank,sharp}
}
console.log(JSON.stringify(economicHelly(),null,2));
