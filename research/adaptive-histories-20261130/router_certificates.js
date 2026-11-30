/* Exact adaptive top-k reserve and versioned omitted-envelope certificates. */
function routerCertificates(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},P=4096,D=64,K=4,LOW=-32,HIGH=32,NT=HIGH-LOW+1,CAP=4096;
let seed=0x5ca78b13;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const better=(a,b)=>a.score>b.score||a.score===b.score&&a.id<b.id;
const sentinel=()=>({id:65535,score:-2147483648});
function bank(kind,n){
 const raw=new Uint8Array(n*D/2),live=new Uint8Array(n);live.fill(1);
 const r={n,raw,live,version:0,get(i,j){let p=i*D+j;return ((this.raw[p>>1]>>(4*(p&1)))&15)-8},set(i,j,v){A(v>=-8&&v<=7,"nibble");let p=i*D+j,s=4*(p&1);this.raw[p>>1]=(this.raw[p>>1]&~(15<<s))|((v+8)<<s)}};
 function split(i,j,total){for(let z=0;z<32;z++){let l=Math.max(-8,total-7*(31-z)),h=Math.min(7,total+8*(31-z));let v=l+rnd(h-l+1);r.set(i,j+z,v);total-=v}A(total===0,"sum")}
 for(let i=0;i<n;i++){
  if(kind==="many_exposed"){let s=i%NT+LOW;split(i,0,-Math.ceil(s*s/4));split(i,32,2*s)}
  else for(let j=0;j<D;j++)r.set(i,j,rnd(16)-8)
 }
 return r
}
function pair(r,i){let a=0,b=0;for(let j=0;j<32;j++){a+=4*r.get(i,j);b+=r.get(i,j+32)}return {id:i,a,b}}
function score(p,t){return {id:p.id,score:p.a+p.b*t}}
function direct(r,i,t,off){let z=0;for(let j=0;j<D;j++)z+=r.get(i,j)*(j<32?4+(off&&j===0?1:0):t);return {id:i,score:z}}
function addTop(a,x,L,stats){
 let j=a.length;while(j){stats.comparisons++;if(!better(x,a[j-1]))break;j--}
 if(j<L){a.splice(j,0,x);if(a.length>L)a.pop()}
}
function top(records,t,L,stats){let a=[];for(let x of records)addTop(a,score(x,t),L,stats);return a}
function rawTop(r,t,off,stats){let a=[];for(let i=0;i<r.n;i++)if(r.live[i])addTop(a,direct(r,i,t,off),K,stats);return a}
function mixture(a){
 let z=0n,d=0n,m=a[a.length-1].score;
 for(let x of a){let w=1n<<BigInt(x.score-m);z+=w*BigInt(x.id%17-8);d+=w}return [z,d]
}
function equal(a,b){return a.length===b.length&&a.every((x,j)=>x.id===b[j].id&&x.score===b[j].score)}
function needBytes(s){return 24+8*NT+8*s.pool.size}
function compile(r,t,B,stats){
 let all=[];for(let i=0;i<r.n;i++)if(r.live[i]){all.push(pair(r,i));stats.buildDot+=D}
 const union=new Set();
 for(let u=LOW;u<=HIGH;u++)for(let x of top(all,u,K+B,stats))union.add(x.id);
 const chosen=24+8*NT+8*union.size<=CAP?union:new Set(top(all,t,K+B,stats).map(x=>x.id));
 let s={pool:new Map(all.filter(x=>chosen.has(x.id)).map(x=>[x.id,x])),upper:Array.from({length:NT},sentinel),version:r.version,fullUnion:chosen===union};
 for(let x of all)if(!chosen.has(x.id))for(let u=LOW;u<=HIGH;u++){let z=score(x,u);stats.comparisons++;if(better(z,s.upper[u-LOW]))s.upper[u-LOW]=z}
 A(needBytes(s)<=CAP,"resident cap");
 stats.builds++;stats.fullUnionBuilds+=+s.fullUnion;stats.peakLogicalScratch=Math.max(stats.peakLogicalScratch,6*all.length+2*union.size+needBytes(s)+8*(K+B));
 return s
}
function evict(s,t,stats){
 while(needBytes(s)>CAP){
  let x=[...s.pool.values()].reduce((a,b)=>better(score(a,t),score(b,t))?b:a);
  s.pool.delete(x.id);for(let u=LOW;u<=HIGH;u++){let z=score(x,u);if(better(z,s.upper[u-LOW]))s.upper[u-LOW]=z;stats.comparisons++}
  stats.evictedRows++
 }
}
function update(s,r,id,t,stats){
 A(s.version+1===r.version,"contiguous version");
 s.pool.delete(id);
 if(r.live[id]){s.pool.set(id,pair(r,id));stats.updateDot+=D}
 // All old omitted rows not changed are still bounded by the old envelope.
 // Changed rows are paid writer data; if evicted, explicitly raise envelope.
 evict(s,t,stats);s.version=r.version;
}
function cert(s,t,stats){
 A(t>=LOW&&t<=HIGH,"domain");let a=top(s.pool.values(),t,K,stats);if(a.length<K)return null;
 return better(a[K-1],s.upper[t-LOW])?a:null
}
function pack(s){
 const bytes=new Uint8Array(needBytes(s)),v=new DataView(bytes.buffer);v.setUint32(0,0x4d315243,true);v.setUint32(4,s.version,true);v.setUint32(8,s.pool.size,true);v.setInt32(12,LOW,true);v.setInt32(16,HIGH,true);
 let i=24;for(let x of s.upper){v.setInt32(i,x.score,true);v.setUint16(i+4,x.id,true);i+=8}
 for(let x of s.pool.values()){A(x.a>=-32768&&x.a<32768&&x.b>=-32768&&x.b<32768,"range");v.setUint16(i,x.id,true);v.setInt16(i+2,x.a,true);v.setInt16(i+4,x.b,true);i+=8}
 let h=2166136261>>>0;for(let j=24;j<bytes.length;j++)h=Math.imul(h^bytes[j],16777619)>>>0;v.setUint32(20,h,true);return bytes
}
function restore(bytes,epoch){
 if(bytes.length<24)return null;let v=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength);
 if(v.getUint32(0,true)!==0x4d315243||v.getUint32(4,true)!==epoch||v.getInt32(12,true)!==LOW||v.getInt32(16,true)!==HIGH)return null;
 let n=v.getUint32(8,true);if(bytes.length!==24+8*NT+8*n||bytes.length>CAP)return null;
 let h=2166136261>>>0;for(let j=24;j<bytes.length;j++)h=Math.imul(h^bytes[j],16777619)>>>0;if(h!==v.getUint32(20,true))return null;
 let s={pool:new Map(),upper:[],version:epoch},i=24;
 for(let j=0;j<NT;j++,i+=8)s.upper.push({score:v.getInt32(i,true),id:v.getUint16(i+4,true)});
 for(let j=0;j<n;j++,i+=8){let id=v.getUint16(i,true);if(s.pool.has(id))return null;s.pool.set(id,{id,a:v.getInt16(i+2,true),b:v.getInt16(i+4,true)})}
 return s
}
// Exhaustive theorem check for arbitrary scores, ties, deletions and fresh
// insertions: retain top k+B; any <=B deletions of original records preserve
// exact top k using only survivors of that pool and all supplied fresh rows.
let deletionChecks=0,lowerChecks=0;
for(let z=0;z<729;z++){
 let x=z,R=Array.from({length:6},(_,id)=>{let score=x%3-1;x=Math.floor(x/3);return {id,score}}).sort((a,b)=>better(a,b)?-1:1);
 for(let b=0;b<=3;b++)for(let mask=0;mask<64;mask++){
  let removed=mask.toString(2).replace(/0/g,"").length;if(removed>b||6-removed<2)continue;
  const fresh=[{id:6,score:(z%5)-2}],f=a=>a.filter(v=>!(mask>>v.id&1)).concat(fresh).sort((a,b)=>better(a,b)?-1:1).slice(0,2);
  A(equal(f(R),f(R.slice(0,2+b))),"reserve theorem");deletionChecks++
 }
 for(let b=0;b<=3;b++)for(let j=0;j<2+b;j++){
  const remove=new Set(R.slice(0,Math.max(0,j-1)).map(x=>x.id)),S=R.filter(x=>!remove.has(x.id)).slice(0,2);
  A(S.some(x=>x.id===R[j].id),"each rank can be exposed");lowerChecks++
 }
}
let cases=[];
for(const [kind,n,T] of [["uniform_stable",2048,24],["many_exposed",2048,24],["hot_small",64,24]]){
 // Same raw/writer/query sequence for B=0,4,12. Queries depend on
 // actual exact top tuple and ratio from previous stage.
 for(const B of [0,4,12]){
  seed=0x8c154eb1;const r=bank(kind,n),rawPages=Math.ceil(r.raw.length/P)+Math.ceil(n/8/P),projectPages=Math.ceil(4*n/P);
  let stats={comparisons:0,buildDot:0,updateDot:0,builds:0,fullUnionBuilds:0,evictedRows:0,peakLogicalScratch:0},refStats={comparisons:0},pStats={comparisons:0},s=null,tab=new Int16Array(n*2);
  for(let i=0;i<n;i++){let p=pair(r,i);tab[2*i]=p.a;tab[2*i+1]=p.b}
  const projRecords=function*(){for(let i=0;i<n;i++)if(tab[2*i]!==-32768)yield {id:i,a:tab[2*i],b:tab[2*i+1]}};
  let t=0,last=null,certRead=1,certWrite=0,rawRead=1,rawLower=1,projRead=1+rawPages,projWrite=projectPages>1?projectPages:0,projCache=-1,rawCache=-1,escapes=0,hits=0,offCalls=0,writerTouches=0,writerBytes=0,peakResident=0,staleRejected=0,tamperRejected=0,trace=[];
  // Raw LRU comparator uses fixed retained page0, full sweep bypass. A
  // separate optimistic lower counts one hit per scan except cold/restart.
  if(projectPages===1)projCache=0;
  for(let step=0;step<T;step++){
   if(step>0&&(kind==="many_exposed"||step%5===0)){
    let id=kind==="many_exposed"?last[step%K].id:rnd(n),was=r.live[id];
    let now=step%3===0?0:1;for(let j=0;j<D;j++)r.set(id,j,rnd(16)-8);r.live[id]=now;r.version++;
    writerTouches+=1+Number(was!==now);writerBytes+=16+D;
    if(rawCache===Math.floor(id*D/2/P))rawCache=-1;
    let pp=Math.floor(id*4/P);if(projectPages>1){projRead+=Number(projCache!==pp);projWrite++;if(projCache===pp)projCache=-1}
    let p=pair(r,id);tab[2*id]=now?p.a:-32768;tab[2*id+1]=p.b;
    if(s)update(s,r,id,t,stats)
   }
   if(step===12){
    rawCache=-1;projCache=-1;
    if(s){let bytes=pack(s);certWrite+=Math.ceil(bytes.length/P);certRead+=Math.ceil(bytes.length/P);s=restore(bytes.slice(),r.version);A(s,"restore");
     staleRejected+=+(restore(bytes,r.version+1)===null);let bad=bytes.slice();bad[bad.length-1]^=1;tamperRejected+=+(restore(bad,r.version)===null)}
    if(projectPages===1){projWrite++;projRead++;projCache=0}
   }
   const off=step===19;
   let expected=rawTop(r,t,off,refStats),actual=null,mode;
   rawRead+=rawPages-Number(rawCache>=0);rawCache=0;
   rawLower+=rawPages-Number(step!==0&&step!==12);
   let projected;
   if(off){projRead+=rawPages;projected=rawTop(r,t,true,pStats)}
   else {projRead+=projectPages-Number(projCache>=0);projCache=0;projected=top(projRecords(),t,K,pStats)}
   A(equal(projected,expected),"projected reference");
   if(off){actual=rawTop(r,t,true,stats);certRead+=rawPages;offCalls++;mode="outside-line"}
   else{
    if(s){A(s.version===r.version,"version");actual=cert(s,t,stats)}
    if(actual){hits++;mode="certified"}
    else {escapes+=+(s!==null);s=compile(r,t,B,stats);certRead+=rawPages;actual=cert(s,t,stats);A(actual,"fresh full bound");mode="compile"}
   }
   A(equal(actual,expected),"router topk exact");
   let [a,b]=mixture(actual),[c,d]=mixture(expected);A(a*d===b*c,"local normalized exact");
   if(s)peakResident=Math.max(peakResident,needBytes(s));
   trace.push({step,t,version:r.version,mode,top:actual.map(x=>x.id),resident:s?needBytes(s):0});
   last=actual;
   // Actual next query depends on previous observed top and exact normalized
   // mark. A public exploration schedule is allowed; no future row values.
   const sign=a<0n?-1:a>0n?1:0;
   t=kind==="many_exposed"?LOW+((step*13+actual[0].id+sign+NT)%NT):Math.max(-2,Math.min(2,sign+(actual[0].id%3)-1));
  }
  cases.push({kind,n,T,B,rawPayloadBytes:r.raw.length+Math.ceil(n/8),rawPages,projectPages,certRead,certWrite,certTotal:certRead+certWrite,rawRead,rawIdealSweepLower:rawLower,projRead,projWrite,projTotal:projRead+projWrite,compiledRawSameCertificate:certRead+certWrite,writerTouches,writerBytes,hits,escapes,offCalls,peakResident,staleRejected,tamperRejected,...stats,rawComparisonCount:refStats.comparisons,projectedComparisonCount:pStats.comparisons,trace})
 }
}
// Tie and normalization falsators: same selected set, different scores
// can change the local ratio; omitted rows change global normalizer.
let a=mixture([{id:0,score:3},{id:1,score:2}]),b=mixture([{id:0,score:4},{id:1,score:2}]);A(a[0]*b[1]!==b[0]*a[1],"local mix witness");
return {scope:"Synthetic exact int4 row data, fixed affine integer query line t=-32..32, exact top4 ordering and local dyadic normalized mark, adaptive requests, writer-paid changes, conservative omitted upper envelope and serialized versioned checkpoint. Same raw projection compiler can implement certificate and ties. Page reads/writes modeled, no real H2D/NVMe/latency; no native SiLU/softmax equivalence or global router contract.",deletionChecks,lowerChecks,cases}
}
console.log(JSON.stringify(routerCertificates(),null,2));
