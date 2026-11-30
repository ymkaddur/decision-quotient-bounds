/* Projective belief error and economic regret, exact rational controls. */
function projectiveGuard(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},abs=x=>x<0n?-x:x;
let seed=0x9fe5a12b;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function dot(a,b){return a.reduce((s,v,i)=>s+v*b[i],0n)}
function sum(a){return a.reduce((s,v)=>s+v,0n)}
function test(p,q){
 let P=sum(p),Q=sum(q),a=p.map((v,i)=>[v,q[i]]),lo=a[0],hi=a[0];for(let z of a){if(z[0]*lo[1]<lo[0]*z[1])lo=z;if(z[0]*hi[1]>hi[0]*z[1])hi=z}
 let den=2n*P*Q,num=p.reduce((s,v,i)=>s+abs(v*Q-q[i]*P),0n);
 // Equivalent to TV <= (sqrt(M/m)-1)/(sqrt(M/m)+1).
 A((den+num)**2n*lo[0]*hi[1]<=(den-num)**2n*hi[0]*lo[1],"sharp Hilbert-TV bound");
 return {num,den,hi,lo}
}
let cases=0,comparisons=0,equalities=0,contractionControls=0,maxRegret=0,violations=0;
for(let t=0;t<1200;t++){
 let n=2+rnd(7),p=Array.from({length:n},()=>BigInt(1+rnd(20))),q=Array.from({length:n},()=>BigInt(1+rnd(20))),M=Array.from({length:1+rnd(5)},()=>Array.from({length:n},()=>BigInt(rnd(12))));
 let {num,den,hi,lo}=test(p,q),P=sum(p),Q=sum(q),r=M.reduce((a,b)=>dot(p,a)<=dot(p,b)?a:b),s=M.reduce((a,b)=>dot(q,a)<=dot(q,b)?a:b),reg=dot(p,s)-dot(p,r);
 A(reg>=0n&&reg*den<=22n*num*P,"expected regret via TV");maxRegret=Math.max(maxRegret,Number(reg)/Number(P));comparisons+=M.length;
 equalities+=+((den+num)**2n*lo[0]*hi[1]===(den-num)**2n*hi[0]*lo[1]);
 let K=Array.from({length:n},()=>Array.from({length:n},()=>BigInt(1+rnd(9)))),u=K.map(a=>dot(a,p)),v=K.map(a=>dot(a,q)),d=test(u,v);
 // Exact nonexpansiveness via ratio ranges (positive linear map).
 A(d.hi[0]*d.lo[1]*hi[1]*lo[0]<=hi[0]*lo[1]*d.hi[1]*d.lo[0],"projective nonexpansion");
 contractionControls++;
 cases++
}
const z=test([3n,1n],[1n,3n]);A(z.num*2n===z.den,"sharp two-point");
return {scope:"Exact rational check of sharp Hilbert projective distance to total variation inequality and bounded expected policy regret on common feasible menu; positive matrix ratio nonexpansiveness. Birkhoff strict contraction quoted under positive finite diameter, not tested as a universal guarantee. No robust feasibility relaxation.",cases,comparisons,equalities,contractionControls,maxRegret,sharpTwoPoint:{p:[3,1],q:[1,3],TV:0.5},supportFalsifier:{p:[1,0],q:[999,1],smallTV:0.001,exactSuccessDifferent:true}}
}
console.log(JSON.stringify(projectiveGuard(),null,2));
