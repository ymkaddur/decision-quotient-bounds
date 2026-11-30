/* Weighted common-success menu compression. */
function successRank(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},pop=x=>{let s=0;for(;x;x&=x-1)s++;return s},abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){let c=a%b;a=b;b=c}return a}
function insert(B,a){let v=a.map(BigInt);for(let {p,b} of B)if(v[p]){let u=v[p],w=b[p];v=v.map((x,j)=>w*x-u*b[j]);let g=v.reduce(gcd,0n);if(g>1n)v=v.map(x=>x/g)}let p=v.findIndex(x=>x!==0n);if(p<0)return false;B.push({p,b:v});B.sort((a,b)=>a.p-b.p);return true}
function rank(rows){let B=[];for(let a of rows)insert(B,a);return B.length}
const choose=(n,k)=>{let r=1;for(let i=1;i<=k;i++)r=r*(n-i+1)/i;return Math.round(r)};
function check(M,c,k){
 let n=M.length,m=c.length,groups=Array.from({length:1<<n},(_,s)=>s).filter(s=>s&&pop(s)<=k);
 let Z=groups.map(s=>Array.from({length:m},(_,j)=>Number(M.every((r,i)=>!(s>>i&1)||r[j]))));
 let r=rank(M),R=rank(Z),bound=Array.from({length:Math.min(r,k)},(_,j)=>choose(r,j+1)).reduce((a,b)=>a+b,0);A(R<=bound,"rank bound");
 let order=Array.from({length:m},(_,j)=>j).sort((a,b)=>c[a]-c[b]||a-b),B=[],kept=[];
 for(let j of order)if(insert(B,Z.map(row=>row[j])))kept.push(j);
 A(kept.length===R,"basis");
 const opt=(row,S)=>Math.min(...S.filter(j=>row[j]).map(j=>c[j]));
 for(let row of Z)A(opt(row,order)===opt(row,kept),"cheapest common success");
 return {r,R,bound,kept:kept.length,groups:groups.length}
}
let seed=0x9fe5a12b;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
let cases=0,groups=0,removed=0,strict=0;
for(let t=0;t<240;t++){let n=2+rnd(5),m=3+rnd(10),k=1+rnd(Math.min(n,3)),M=Array.from({length:n},()=>Array.from({length:m},()=>rnd(2))),c=Array.from({length:m},()=>rnd(9));let z=check(M,c,k);cases++;groups+=z.groups;removed+=m-z.kept;strict+=+(m>z.kept)}
let extremal=[];for(let r=3;r<=7;r++)for(let k=1;k<r;k++){
 let C=Array.from({length:1<<r},(_,s)=>s).filter(s=>pop(s)===k),M=Array.from({length:r},(_,i)=>C.map(s=>s>>i&1)),v=check(M,C.map(()=>1),k);
 A(v.r===r&&v.kept===C.length,"extremal");extremal.push({r,k,...v})
}
return {scope:"Exact rational rank of Boolean common-success lift, cheapest menu preserved by cost-ordered independent columns; full finite incidence known and fixed program costs independent of world/group. Random controls and complete k-subset extremal menus. Not log-rank communication protocol or native gain.",cases,groups,removed,strict,extremal,worldDependentCostFalsifier:{success:[[1,1],[1,1]],cost:[[0,1],[1,0]],rank:1,needed:2}}
}
console.log(JSON.stringify(successRank(),null,2));
