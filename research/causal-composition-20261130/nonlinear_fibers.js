/* BigInt exact piecewise-quadratic star fibers and independent ReLU fusion. */
function nonlinearFibers(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
let seed=0x187efc12;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
const B=x=>BigInt(x),dot=(q,x)=>q.reduce((s,v,i)=>s+B(v)*B(x[i]),0n);
function evalp(p,t){return (p[0]*t+p[1])*t+p[2]}
function first(l,h,pred){let a=l,b=h+1n;while(a<b){const m=a+(b-a)/2n;if(pred(m))b=m;else a=m+1n}return a}
function monotone(p,l,h){
 if(l>=h||p[0]===0n)return [[l,h]];
 // Delta p(t)=2A*t+A+B. At the first change of sign, both
 // integer monotone pieces share the extremizing integer vertex.
 const a=p[0],k=first(l,h-1n,t=>a>0n?2n*a*t+a+p[1]>=0n:2n*a*t+a+p[1]<=0n);
 return k===l||k===h?[[l,h]]:[[l,k],[k,h]]
}
function normalize(I){let out=[];I=I.filter(([l,h])=>l<=h).sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);for(const [l,h] of I){if(out.length&&l<=out[out.length-1][1]+1n)out[out.length-1][1]=max(h,out[out.length-1][1]);else out.push([l,h])}return out}
function restrict(p,l,h,low,high){
 const out=[];
 for(const [a,b] of monotone(p,l,h)){
  let q=p,lo=low,hi=high;
  if(evalp(p,a)>evalp(p,b)){q=p.map(x=>-x);lo=high===null?null:-high;hi=low===null?null:-low}
  const x=lo===null?a:first(a,b,t=>evalp(q,t)>=lo),y=hi===null?b:first(a,b,t=>evalp(q,t)>hi)-1n;
  if(x<=y)out.push([x,y])
 }return normalize(out)
}
function reluProduct(g,u,I){
 const p=[g[0]*u[0],g[0]*u[1]+g[1]*u[0],g[1]*u[1]],z=[];
 for(const [l,h] of I){
  for(const [a,b] of restrict([0n,...g],l,h,1n,null))z.push({l:a,h:b,p});
  for(const [a,b] of restrict([0n,...g],l,h,null,0n))z.push({l:a,h:b,p:[0n,0n,0n]})
 }return z
}
function support(parts){
 let lo=null,hi=null;for(const {l,h,p} of parts)for(const [a,b] of monotone(p,l,h))for(const t of [a,b]){
  const v=evalp(p,t);lo=lo===null?v:min(lo,v);hi=hi===null?v:max(hi,v)
 }return lo===null?null:[lo,hi]
}
function observe(parts,lo,hi){return normalize(parts.flatMap(({l,h,p})=>restrict(p,l,h,lo,hi)))}
function star(T,A0,B0,L,U){
 // x=(t,A-t,B-t,T-A-B+t); all bounds are inclusive
 const z=T-A0-B0,l=max(max(L[0],A0-U[1]),max(B0-U[2],L[3]-z)),h=min(min(U[0],A0-L[1]),min(B0-L[2],U[3]-z));
 return l>h?[]:[[l,h]]
}
function direction(q,T,A0,B0){return [q[0]-q[1]-q[2]+q[3],q[1]*A0+q[2]*B0+q[3]*(T-A0-B0)]}
const set=I=>I.flatMap(([l,h])=>{let a=[];for(let t=l;t<=h;t++)a.push(t);return a});
let cases=0,thresholdChecks=0,equalityChecks=0,constantAfter=0,ambiguous=0,empty=0,maxIntervals=0;
for(let trial=0;trial<1200;trial++){
 const L=Array.from({length:4},()=>B(rnd(12)-10)),U=L.map(x=>x+B(rnd(17))),x=L.map((v,i)=>v+B(rnd(Number(U[i]-v+1n))));
 let T=x.reduce((s,v)=>s+v,0n),a=x[0]+x[1],b=x[0]+x[2];if(trial%11===0)T+=B(rnd(30)-15);
 const I=star(T,a,b,L,U),ts=set(I);
 if(!ts.length){empty++;continue}
 const Q=Array.from({length:4},()=>Array.from({length:4},()=>B(rnd(33)-16))),g=direction(Q[0],T,a,b),u=direction(Q[1],T,a,b),G=direction(Q[2],T,a,b),U2=direction(Q[3],T,a,b);
 const p=reluProduct(g,u,I),s=support(p),native=t=>{const w=[t,a-t,b-t,T-a-b+t];return max(0n,dot(Q[0],w))*dot(Q[1],w)};
 const v=ts.map(native),lo=v.reduce(min),hi=v.reduce(max);A(s[0]===lo&&s[1]===hi,"quad support");
 const y=v[rnd(v.length)],theta=B(rnd(61)-30);
 for(const [l,h] of [[y,y],[theta,null],[null,theta-1n]]){
  const J=observe(p,l,h),ref=ts.filter(t=>(l===null||native(t)>=l)&&(h===null||native(t)<=h)),tt=set(J);
  A(tt.length===ref.length&&tt.every((x,i)=>x===ref[i]),"preimage");
  const s2=support(reluProduct(G,U2,J));const vals=ref.map(t=>{const w=[t,a-t,b-t,T-a-b+t];return max(0n,dot(Q[2],w))*dot(Q[3],w)});
  if(vals.length){A(s2[0]===vals.reduce(min)&&s2[1]===vals.reduce(max),"second consumer");if(ref.length>1&&s2[0]===s2[1])constantAfter++;if(ref.length>1&&s2[0]!==s2[1])ambiguous++}
  else A(s2===null,"empty second");
  maxIntervals=Math.max(maxIntervals,J.length);if(l===h)equalityChecks++;else thresholdChecks++;
 }cases++;
}
const big=10n**18n,I=[[-big,big]],square=[1n,0n,0n],J=normalize(restrict(square,-big,big,1n,1n));
A(J.length===2&&J[0][0]===-1n&&J[1][0]===1n,"large exact roots");
const even=support(J.map(([l,h])=>({l,h,p:square}))),odd=support(J.map(([l,h])=>({l,h,p:[0n,1n,0n]})));
A(even[0]===1n&&even[1]===1n&&odd[0]===-1n&&odd[1]===1n,"future separability");
// Independent ReLU primitive-gate aggregation supplied by worker-4.
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){let r=a%b;a=b;b=r}return a}
const rows=[];
for(let i=0;i<64;i++){let h=i%2?[2,-1]:[1,2],k=[-3,-2,-1,1,2,3][rnd(6)];rows.push({g:h.map(v=>v*k),u:[rnd(7)-3,rnd(7)-3],a:rnd(2)?1:-1})}
const D=new Map();
for(const {g,u,a} of rows){let k=g.reduce(gcd,0);if(!k)continue;if(g.find(v=>v)!==Math.abs(g.find(v=>v)))k=-k;
 const h=g.map(v=>v/k),key=h.join(",")+":"+Math.sign(k);if(!D.has(key))D.set(key,{h,s:Math.sign(k),v:[0,0]});
 const e=D.get(key);for(let j=0;j<2;j++)e.v[j]+=a*Math.abs(k)*u[j]
}
let fused=0;
for(let x=-16;x<=16;x++)for(let y=-16;y<=16;y++){
 const v=[x,y],ref=rows.reduce((s,r)=>s+B(r.a)*max(0n,dot(r.g,v))*dot(r.u,v),0n),got=[...D.values()].reduce((s,r)=>s+max(0n,B(r.s)*dot(r.h,v))*dot(r.v,v),0n);
 A(ref===got&&max(0n,ref-7n)===max(0n,got-7n),"fused ReLU");fused++;
}
return {scope:"Exact integer star fiber with two successive ReLU-times-linear consumers; BigInt piecewise quadratic support and preimages. Second observation must actually be paid or supplied; not a free native output. Separate independent synthetic primitive-gate aggregation, not SwiGLU or backend equivalence.",cases,empty,thresholdChecks,equalityChecks,constantAfter,ambiguous,maxIntervals,largeWitness:{range:"[-10^18,10^18]",observation:"t^2=1",fiber:[-1,1],nextEven:[1,1],nextOdd:[-1,1]},fusedReLU:{rows:64,groups:D.size,inputs:fused}};
}
console.log(JSON.stringify(nonlinearFibers(),null,2));
