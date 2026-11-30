/* Exact joint full-row gate/up support: continuous zonotope and discrete DP. */
function jointNonlinearSupport(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
let seed=0x9ac18ef7;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
const B=x=>BigInt(x),abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){let r=a%b;a=b;b=r}return a}
function Q(n,d=1n){A(d!==0n,"denominator");if(d<0n){n=-n;d=-d}let g=gcd(n,d);return [n/g,d/g]}
const cmp=(x,y)=>{let z=x[0]*y[1]-y[0]*x[1];return z<0n?-1:z>0n?1:0};
const add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),str=x=>x[0]+"/"+x[1];
const value=(g,u)=>max(0n,g)*u;
function vertices(a,b,L,U,c,d){
 let v=[c,d],gen=[];
 for(let i=0;i<a.length;i++){
  v[0]+=a[i]*L[i];v[1]+=b[i]*L[i];let x=a[i]*(U[i]-L[i]),y=b[i]*(U[i]-L[i]);if(!x&&!y)continue;
  if(y<0n||y===0n&&x<0n){v[0]+=x;v[1]+=y;x=-x;y=-y}gen.push([x,y])
 }
 gen.sort((a,b)=>{let z=a[0]*b[1]-a[1]*b[0];return z>0n?-1:z<0n?1:0});
 let out=[v.slice()];for(const g of gen.concat(gen.map(([x,y])=>[-x,-y]))){v=[v[0]+g[0],v[1]+g[1]];out.push(v)}
 A(out[0][0]===v[0]&&out[0][1]===v[1],"polygon close");return out;
}
function continuous(a,b,L,U,c,d){
 const V=vertices(a,b,L,U,c,d);let lo=null,hi=null,checks=0;
 function offer(v){checks++;if(lo===null||cmp(v,lo)<0)lo=v;if(hi===null||cmp(v,hi)>0)hi=v}
 if(V.length===1){offer(Q(value(...V[0])));return {lo,hi,vertices:0,checks}}
 for(let i=1;i<V.length;i++){
  const [g,u]=V[i-1],[h,v]=V[i],dg=h-g,du=v-u;
  offer(Q(value(g,u)));offer(Q(value(h,v)));
  const points=[Q(0n),Q(1n)];
  if(dg!==0n){let t=Q(-g,dg);if(cmp(t,Q(0n))>=0&&cmp(t,Q(1n))<=0){points.push(t);offer(Q(0n))}}
  const alpha=dg*du,beta=g*du+u*dg;
  if(alpha!==0n){const t=Q(-beta,2n*alpha);if(cmp(t,Q(0n))>=0&&cmp(t,Q(1n))<=0){
   const gt=add(Q(g),mul(Q(dg),t)),ut=add(Q(u),mul(Q(du),t));
   if(cmp(gt,Q(0n))>=0)offer(mul(gt,ut))
  }}
 }
 return {lo,hi,vertices:V.length-1,checks}
}
function discrete(a,b,L,U,c,d){
 let S=new Map([[c+","+d,[c,d]]]),states=1,transitions=0;
 for(let i=0;i<a.length;i++){
  const T=new Map();for(const [g,u] of S.values())for(let x=L[i];x<=U[i];x++){
   let p=g+a[i]*x,q=u+b[i]*x;T.set(p+","+q,[p,q]);transitions++
  }S=T;states+=S.size
 }
 let lo=null,hi=null;for(const [g,u] of S.values()){let v=value(g,u);lo=lo===null?v:min(lo,v);hi=hi===null?v:max(hi,v)}
 return {lo,hi,states,transitions,pairs:S.size}
}
function brute(a,b,L,U,c,d){
 let lo=null,hi=null,n=0;
 function go(i,g,u){if(i===a.length){let v=value(g,u);lo=lo===null?v:min(lo,v);hi=hi===null?v:max(hi,v);n++;return}for(let t=L[i];t<=U[i];t++)go(i+1,g+a[i]*t,u+b[i]*t)}
 go(0,c,d);return {lo,hi,n}
}
function independent(a,b,L,U,c,d){
 let gl=c,gh=c,ul=d,uh=d;for(let i=0;i<a.length;i++){gl+=min(a[i]*L[i],a[i]*U[i]);gh+=max(a[i]*L[i],a[i]*U[i]);ul+=min(b[i]*L[i],b[i]*U[i]);uh+=max(b[i]*L[i],b[i]*U[i])}
 let v=[value(gl,ul),value(gl,uh),value(gh,ul),value(gh,uh)];return [v.reduce(min),v.reduce(max)]
}
// Independent continuous check: enumerate all box vertices, form convex
// hull by a separate monotone chain, then scan its edges by same rational
// stationary-point formula. This validates polygon construction as well.
function hullBrute(a,b,L,U,c,d){
 let pts=[];for(let m=0;m<2**a.length;m++){
  let g=c,u=d;for(let i=0;i<a.length;i++){const t=m>>i&1?U[i]:L[i];g+=a[i]*t;u+=b[i]*t}pts.push([g,u])
 }
 pts.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:a[1]<b[1]?-1:a[1]>b[1]?1:0);
 pts=pts.filter((x,i)=>!i||x[0]!==pts[i-1][0]||x[1]!==pts[i-1][1]);
 if(pts.length<2)return {lo:Q(value(...pts[0])),hi:Q(value(...pts[0]))}
 const cross=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
 function chain(p){let out=[];for(const x of p){while(out.length>=2&&cross(out[out.length-2],out[out.length-1],x)<=0n)out.pop();out.push(x)}return out}
 const C=chain(pts).slice(0,-1).concat(chain(pts.slice().reverse()).slice(0,-1));C.push(C[0]);
 let lo=null,hi=null;
 function offer(q){if(lo===null||cmp(q,lo)<0)lo=q;if(hi===null||cmp(q,hi)>0)hi=q}
 for(let i=1;i<C.length;i++){
  const [x,y]=C[i-1],[z,w]=C[i],p=z-x,q=w-y;
  offer(Q(value(x,y)));offer(Q(value(z,w)));if((x<=0n&&z>=0n)||(z<=0n&&x>=0n))offer(Q(0n));
  if(p*q!==0n){
   const t=Q(-(x*q+y*p),2n*p*q);if(cmp(t,Q(0n))>=0&&cmp(t,Q(1n))<=0){
    let g=Q(x*t[1]+p*t[0],t[1]),u=Q(y*t[1]+q*t[0],t[1]);if(g[0]>=0n)offer(mul(g,u))
   }
  }
 }return {lo,hi}
}
let cases=0,bruteWorlds=0,dpTransitions=0,dpStates=0,correlatedStrict=0,integralityGaps=0,constant=0,polygonChecks=0,maxPairs=0;
for(let trial=0;trial<420;trial++){
 const n=1+rnd(7),a=Array.from({length:n},()=>B(rnd(19)-9)),b=Array.from({length:n},()=>B(rnd(19)-9)),L=a.map(()=>B(rnd(9)-5)),U=L.map(x=>x+B(rnd(4))),c=B(rnd(31)-15),d=B(rnd(31)-15);
 if(trial%9===0)for(let j=0;j<n;j++)b[j]=-a[j]; // rank-one correlation
 const C=continuous(a,b,L,U,c,d),H=hullBrute(a,b,L,U,c,d),D=discrete(a,b,L,U,c,d),R=brute(a,b,L,U,c,d),I=independent(a,b,L,U,c,d);
 A(D.lo===R.lo&&D.hi===R.hi,"integer support");A(cmp(C.lo,H.lo)===0&&cmp(C.hi,H.hi)===0,"zonotope vs hull");
 A(cmp(Q(I[0]),C.lo)<=0&&cmp(C.hi,Q(I[1]))<=0&&cmp(C.lo,Q(D.lo))<=0&&cmp(Q(D.hi),C.hi)<=0,"sandwich");
 correlatedStrict+=+(cmp(Q(I[0]),C.lo)<0||cmp(C.hi,Q(I[1]))<0);integralityGaps+=+(cmp(C.lo,Q(D.lo))<0||cmp(Q(D.hi),C.hi)<0);
 constant+=+(D.lo===D.hi);cases++;bruteWorlds+=R.n;dpTransitions+=D.transitions;dpStates+=D.states;polygonChecks+=C.checks;maxPairs=Math.max(maxPairs,D.pairs);
}
const W=continuous([2n],[-2n],[0n],[1n],1n,3n),D=discrete([2n],[-2n],[0n],[1n],1n,3n);
A(str(W.hi)==="4/1"&&D.hi===3n,"integrality witness");
return {scope:"Exact rational zonotope bounds for continuous independent box latents, exact integer attainable-pair DP for ReLU(g)*u over full row sums. No native FP, no learned model. Independent brute hull and integer enumeration.",cases,bruteWorlds,dpTransitions,dpStates,correlatedStrict,integralityGaps,constant,polygonChecks,maxPairs,witness:{g:"1+2t",u:"3-2t",t:[0,1],independentUpper:"9",continuousUpper:str(W.hi),integerUpper:D.hi.toString()}};
}
console.log(JSON.stringify(jointNonlinearSupport(),null,2));
