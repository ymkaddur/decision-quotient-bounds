/* Monotone resource-boundary universal substitution. */
function monotoneProfiles(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},neg=-Infinity;
let seed=0x5ca78b13;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const M=7; // finite cost bounds in this test
function closure(g,le){return g.map((_,j)=>Math.max(...g.filter((v,i)=>le(i,j))))}
function val(F,v){return Math.min(...F.map(g=>Math.max(...g.map((x,i)=>x+v[i]))))}
function dom(F,G,le){const X=F.map(g=>closure(g,le));return G.every(g=>{const h=closure(g,le);return X.some(x=>x.every((v,i)=>v<=h[i]))})}
function separator(F,g,le){
 const h=closure(g,le),v=h.map(x=>x===neg?M+1:-x);
 A(v.every((x,i)=>v.every((y,j)=>!le(i,j)||x>=y)),"antitone separator");
 A(val([g],v)===0,"normalization");A(val(F,v)>0,"strict separator");return v
}
// Complete enumeration of all small profiles and antitone continuations.
// Costs 0..2, absent -infty. Three ordered budget values, capacity fixed.
const all=[];
for(let z=0;z<64;z++){let g=Array.from({length:3},(_,i)=>((z>>(2*i))&3)-1).map(x=>x===-1?neg:x);if(g.some(x=>x!==neg))all.push(g)}
let tests=0,strictReduction=0,separators=0;
const le=(i,j)=>i<=j,identity=(i,j)=>i===j;
for(let i=0;i<all.length;i++)for(let j=i;j<all.length;j++)for(let k=0;k<all.length;k++){
 let F=[all[i],all[j]],G=[all[k]],d=dom(F,G,le);
 if(!d){separator(F,G[0],le);separators++}
 else {for(let a=-2;a<=4;a++)for(let b=-2;b<=a;b++)for(let c=-2;c<=b;c++)A(val(F,[a,b,c])<=val(G,[a,b,c]),"antitone sufficiency")}
 strictReduction+=+(d&&!dom(F,G,identity));tests++;
}
// Partial order: a public state and two independently substitutable
// resource dimensions. More of either resource never worsens continuation.
let posetTests=0,strict=0,posetSeparators=0,evalChecks=0,witness=null;
const coords=Array.from({length:8},(_,i)=>[i>>2,(i>>1)&1,i&1]);
const order=(i,j)=>coords[i][0]===coords[j][0]&&coords[i][1]<=coords[j][1]&&coords[i][2]<=coords[j][2];
function randomProfile(){let g=coords.map(()=>rnd(4)?rnd(M+1):neg);if(g.every(x=>x===neg))g[0]=0;return g}
for(let t=0;t<400;t++){
 let F=Array.from({length:1+rnd(4)},randomProfile),G=Array.from({length:1+rnd(4)},randomProfile),d=dom(F,G,order),raw=dom(F,G,identity);
 A(!raw||d,"restriction");
 if(!d){const g=G.find(g=>!dom(F,[g],order)),v=separator(F,g,order);A(val(F,v)>val(G,v),"separator family");posetSeparators++}
 for(let k=0;k<20;k++){let v=closure(coords.map(()=>rnd(10)),order).map(x=>10-x);A(val(F,v)===val(F.map(g=>closure(g,order)),v),"upper closure");if(d)A(val(F,v)<=val(G,v),"order");evalChecks++}
 if(d&&!raw){strict++;if(!witness)witness={F:F.map(g=>g.map(x=>Number.isFinite(x)?x:null)),G:G.map(g=>g.map(x=>Number.isFinite(x)?x:null))}}
 posetTests++;
}
// Explicit exact equality under monotone continuation, but not arbitrary:
const low=[[5,neg]],redundant=[[5,4]],l2=(i,j)=>i<=j;
A(dom(low,redundant,l2)&&dom(redundant,low,l2)&&!dom(redundant,low,identity),"monotone equivalence");
A(val(low,[0,10])===5&&val(redundant,[0,10])===14,"guard invalidates monotonicity");
// Signed resource consumption, prefix peak. Exact sequential composition.
const sum=a=>a.reduce((s,v)=>s+v,0),profile=a=>{let s=0,h=0;for(let v of a){s+=v;h=Math.max(h,s)}return [s,h]},compose=([s,h],[t,k])=>[s+t,Math.max(h,s+k)];
let peakChecks=0,netFalse=0;
const seq=[];for(let n=0;n<=4;n++)for(let i=0;i<5**n;i++){let a=[],j=i;for(let k=0;k<n;k++){a.push(j%5-2);j=Math.floor(j/5)}seq.push(a)}
for(let i=0;i<2500;i++){let a=seq[rnd(seq.length)],b=seq[rnd(seq.length)],c=seq[rnd(seq.length)],p=profile(a),q=profile(b),r=profile(c),z=profile([...a,...b,...c]);A(compose(compose(p,q),r).join()===z.join()&&compose(p,compose(q,r)).join()===z.join(),"peak composition");let B=rnd(7),h=z[1];netFalse+=+(z[0]<=B&&h>B);peakChecks++}
return {scope:"Exact universal robust continuation comparison for finite deterministic causal policy families with antitone continuation values over declared boundary resource order; exhaustive and random algebraic controls. Signed sequential prefix-credit monoid, not concurrent scheduling or native I/O.",tests,separators,strictReduction,posetTests,posetSeparators,strict,evalChecks,witness,explicit:{low:[5,null],redundant:[5,4],nonmonotoneContinuation:[0,10],values:[5,14]},peakChecks,netFalse}
}
console.log(JSON.stringify(monotoneProfiles(),null,2));
