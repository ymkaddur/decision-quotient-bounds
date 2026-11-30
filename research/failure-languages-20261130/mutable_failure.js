/* Exact update conditions for failure-language summaries. */
function mutableFailure(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},sub=(a,b)=>(a&b)===a,pop=x=>{let s=0;for(;x;x&=x-1)s++;return s};
const union=S=>S.reduce((a,b)=>a|b,0),canon=S=>[...new Set(S)].sort((a,b)=>a-b);
function maximal(S){let U=canon(S);return U.filter(x=>!U.some(y=>y!==x&&sub(x,y)))}
function mono(f,n){for(let x=0;x<1<<n;x++)for(let y=0;y<1<<n;y++)if(sub(x,y)&&!sub(f[x],f[y]))return false;return true}
function distribute(f,n){for(let x=0;x<1<<n;x++)for(let y=0;y<1<<n;y++)if(f[x|y]!== (f[x]|f[y]))return false;return true}
function family(n){let out=[];for(let m=1;m<1<<(1<<n);m++)out.push(Array.from({length:1<<n},(_,i)=>i).filter(i=>m>>i&1));return out}
const S=family(3);
let funcs=0,join=0,monotone=0,tests=0,maximalChecks=0,joinSeparators=0,monotoneSeparators=0,necessary=0;
for(let f0=0;f0<256;f0++){
 let f=Array.from({length:8},(_,i)=>f0>>i&1),j=distribute(f,3),m=mono(f,3);funcs++;join+=+j;monotone+=+m;
 let good=true,maxgood=true;
 for(let X of S){let a=union(X.map(x=>f[x])),b=f[union(X)],c=union(maximal(X).map(x=>f[x]));good&&=a===b;maxgood&&=a===c;tests++;maximalChecks++}
 A(j===good&&m===maxgood,"necessary sufficient");
 joinSeparators+=+!good;monotoneSeparators+=+!maxgood;
}
// Check exact family identity vs all possible single-bit predicates and
// monotone predicates. Individual Boolean tests for membership separate sets;
// monotone conjunction tests separate down-closures.
let familyPairs=0,unionCollisions=0,maximalCollisions=0,distinguished=0;
for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){
 let a=S[i],b=S[j],ua=union(a),ub=union(b),ma=maximal(a).join(),mb=maximal(b).join();
 unionCollisions+=+(ua===ub);maximalCollisions+=+(ma===mb);
 let diff=false;for(let q=0;q<8;q++){let f=X=>+X.some(x=>sub(q,x));if(f(a)!==f(b))diff=true}
 A(diff===(ma!==mb),"positive-conjunction separation");
 let w=Array.from({length:8},(_,q)=>q).find(q=>a.includes(q)!==b.includes(q));A(w!==undefined,"exact mask predicate");distinguished++;familyPairs++;
}
// Version transition relation defined on observed full transcript and
// old failure mask only. Receipt observed; preserve the joint relation,
// not union of failure bits independently of the transcript.
let seed=0x5ca78b13;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>8)%n}
function run(t){
 let p=3,n=4+rnd(7),r=3,H=3,original=[];
 for(let i=0;i<n;i++)original.push({z:rnd(1<<p),bad:rnd(1<<r),id:i});
 function project(P){let M=new Map();for(let x of P){let a=M.get(x.z)??[];a.push(x.bad);M.set(x.z,canon(a))}return M}
 function norm(M){return JSON.stringify([...M].sort((a,b)=>a[0]-b[0]).map(([z,S])=>[z,canon(S)]))}
 let P=original,Q=project(P),checks=0,peakP=P.length,peakQ=[...Q.values()].reduce((s,a)=>s+a.length,0);
 for(let stage=0;stage<H;stage++){
  let T=Array.from({length:1<<p},()=>Array.from({length:1<<r},()=>Array.from({length:1+rnd(2)},()=>({z:rnd(1<<p),bad:rnd(1<<r),receipt:rnd(2)}))));
  let full=P.flatMap(x=>T[x.z][x.bad].map(y=>({...y,id:x.id}))),Z=new Map();
  for(let [z,B] of Q)for(let b of B)for(let y of T[z][b]){if(!Z.has(y.receipt))Z.set(y.receipt,[]);Z.get(y.receipt).push(y)}
  let receipts=[...new Set(full.map(x=>x.receipt))];for(let o of receipts){let F=project(full.filter(x=>x.receipt===o)),G=project(Z.get(o));A(norm(F)===norm(G),"exact receipt transport");checks++}
  let o=receipts[rnd(receipts.length)];P=full.filter(x=>x.receipt===o);Q=project(Z.get(o));peakP=Math.max(peakP,P.length);peakQ=Math.max(peakQ,[...Q.values()].reduce((s,a)=>s+a.length,0));
 }
 return {checks,peakP,peakQ}
}
let edits=0,peakFull=0,peakQuotient=0;
for(let t=0;t<240;t++){let r=run(t);edits+=r.checks;peakFull=Math.max(peakFull,r.peakP);peakQuotient=Math.max(peakQuotient,r.peakQ)}
return {scope:"Exact algebra of failure-mask summaries under deterministic remapping and typed transcript/mask-dependent version transitions with observed receipts. Exhaust all nonempty families of 3-bit masks and every Boolean output map; exact joint receipt transport vs explicit hidden IDs. No physical or probabilistic claim.",funcs,join,monotone,tests,maximalChecks,joinSeparators,monotoneSeparators,familyPairs,unionCollisions,maximalCollisions,distinguished,randomVersionModels:240,edits,peakFull,peakQuotient,witness:{A:[1,2],B:[3],sameUnion:3,andMaskOutputs:[0,1],maximalSame:false,arbitraryVersionFalsifier:{A:[3],B:[0,3],sameMaximal:[3],notFailureOutputs:[0,1]}}}
}
console.log(JSON.stringify(mutableFailure(),null,2));
