/* Exact private-cell robust experiment comparison. */
function privateProfiles(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},N=-Infinity;
function d(a,b){return Math.max(...a.map((v,i)=>v===N?N:b[i]===N?Infinity:v-b[i]))}
function value(F,L){return Math.min(...F.map(f=>Math.max(...f.map(a=>Math.min(...L.map(l=>Math.max(...a.map((v,i)=>v+l[i]))))))))}
function gap(F,G){return Math.max(...G.map(g=>Math.min(...F.map(f=>Math.max(...f.map(a=>Math.min(...g.map(b=>d(a,b)))))))))}
function separate(g,M){return g.map(b=>b.map(v=>v===N?M:-v))}
const P=[];
for(let a of [N,0,1,2])for(let b of [N,0,1,2])if(a!==N||b!==N)P.push([a,b]);
const E=[];for(let i=0;i<P.length;i++)for(let j=i;j<P.length;j++)E.push([P[i],P[j]]);
const L=[];for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)L.push([a,b]);
let cases=0,finite=0,infinite=0,strict=0,sep=0,menuChecks=0;
for(let f of E)for(let g of E){
 const F=[f],G=[g],q=gap(F,G),menu=separate(g,20),v=value(F,menu)-value(G,menu);
 if(Number.isFinite(q)){A(v===q,"sharp gap");finite++;strict+=+(q<0)}else{A(v>=18,"unbounded gap");infinite++}sep++;
 // Direct enumeration of possible continuation policies: one action per
 // signal. Independent of inner min/max evaluation.
 function brute(F,menu){let best=Infinity;for(let f of F)for(let a of menu)for(let b of menu){
  let w=Math.max(...f[0].map((v,i)=>v+a[i]),...f[1].map((v,i)=>v+b[i]));best=Math.min(best,w)
 }return best}
 A(brute(F,menu)===value(F,menu)&&brute(G,menu)===value(G,menu),"policy enumeration");
 for(let i=0;i<L.length;i+=6){let m=[L[i],L[(i*7+3)%L.length]],v=value(F,m)-value(G,m);A(v<=q,"upper bound");menuChecks++}
 cases++;
}
let seed=0x9fe5a12b;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function cell(n){let a=Array.from({length:n},()=>rnd(4)?rnd(8):N);if(a.every(v=>v===N))a[0]=0;return a}
function family(n){return Array.from({length:1+rnd(3)},()=>Array.from({length:1+rnd(3)},()=>cell(n)))}
let families=0,familySeparators=0,unbounded=0,nonzero=0,strictInfo=0;
for(let i=0;i<600;i++){
 let n=2+rnd(4),F=family(n),G=family(n),q=gap(F,G),g=G.reduce((a,b)=>gap(F,[a])>=gap(F,[b])?a:b),m=separate(g,100),v=value(F,m)-value(G,m);
 if(Number.isFinite(q)){A(v===q,"family sharp gap");familySeparators++;nonzero+=+(q!==0)}else {A(v>=90,"family unbounded");unbounded++}
 for(let k=0;k<8;k++){let l=Array.from({length:1+rnd(4)},()=>Array.from({length:n},()=>rnd(15)-7));A(value(F,l)-value(G,l)<=q,"family bound");menuChecks++}
 // Replace each private cell by its union with componentwise max
 // past cost. This loses information and cannot improve robust value.
 let union=F.map(f=>[f[0].map((_,j)=>Math.max(...f.map(a=>a[j])))]),l=[[...Array(n)].map((_,j)=>j),[...Array(n)].map((_,j)=>n-1-j)];
 let a=value(F,l),b=value(union,l);A(a<=b,"forget signal");strictInfo+=+(a<b);families++;
}
// two past-cost vectors with same unweighted marginal costs.
const A0=[[[0,1]]],B0=[[[1,0]]],C=[[0,1]];
A(value(A0,C)===2&&value(B0,C)===1,"correlation");
const hidden=[[[0,0]]],privateInfo=[[[0,N],[N,0]]],actions=[[0,1],[1,0]];
A(value(hidden,actions)===1&&value(privateInfo,actions)===0,"private info");
return {scope:"Finite deterministic causal prefix policy families, privately observable signal cells, common finite continuation menu of hidden-state cost vectors, rectangular continuation conditioned on sufficient latent boundary. Exact directed universal loss gap (possibly infinity); independent policy enumeration. No stochastic expected-value or native timing claim.",cases,finite,infinite,strict,sep,menuChecks,families,familySeparators,unbounded,nonzero,strictInfo,correlation:[2,1],privateInformation:[1,0]}
}
console.log(JSON.stringify(privateProfiles(),null,2));
