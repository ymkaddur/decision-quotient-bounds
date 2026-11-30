/* Targeted moment compilation, exact disk bucket and raw-scan comparators. */
function menuComparator(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},B=x=>BigInt(x),P=4096,d=5,G=64,D=16,N=16384,per=256,dim=D+1;
const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n},fields=[0,1,2,4,8,16];
const zero=()=>Array(dim).fill(0n),eq=(a,b)=>a.every((v,i)=>v===b[i]);
let seed=0x218d8b15;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const key=id=>Math.floor(id/per),weight=(q,k)=>1n<<B(pop(k&q.p)+pop(q.n)-pop(k&q.n)),active=(q,k)=>q.mask>>(k>>d)&1;
const q0={mask:3,p:3,n:0},wide={mask:3,p:7,n:0};
function rawBank(){
 let cols=Array.from({length:D},()=>new Uint8Array(N/2)),alive=new Uint8Array(N);alive.fill(1);
 const r={cols,alive,get(i,j){return (this.cols[j][i>>1]>>(4*(i&1))&15)-8},set(i,j,v){let a=4*(i&1);this.cols[j][i>>1]=(this.cols[j][i>>1]&~(15<<a))|((v+8)<<a)}};
 for(let i=0;i<N;i++)for(let j=0;j<D;j++)r.set(i,j,rnd(16)-8);return r
}
function row(r,i){return [B(r.alive[i]),...Array.from({length:D},(_,j)=>B(r.alive[i]*r.get(i,j)))]}
function add(a,b,m=1n){for(let j=0;j<dim;j++)a[j]+=m*b[j]}
function summary(mask=3){return {mask,data:Array.from({length:2},(_,g)=>mask>>g&1?fields.map(zero):null)}}
function update(s,k,v){let g=k>>d,ops=0;if(s.mask>>g&1)for(let j=0;j<fields.length;j++)if((k&fields[j])===fields[j]){add(s.data[g][j],v);ops+=dim}return ops}
function compileTarget(r,q){
 let s=summary(),y=zero(),ops=0,visits=0;
 for(let i=0;i<N;i++)if(r.alive[i]){
  let v=row(r,i),k=key(i);ops+=update(s,k,v);
  if(active(q,k)){add(y,v,weight(q,k));ops+=2*dim}
  visits++
 }return {s,y,ops,visits,transientBytes:24+(12+1)*dim*8}
}
function query(s,q){
 if((s.mask&q.mask)!==q.mask||pop(q.p|q.n)>1)return null;
 let z=zero(),j=(q.p|q.n)===0?0:1+31-Math.clz32(q.p|q.n);
 for(let g=0;g<2;g++)if(q.mask>>g&1){
  const a=s.data[g];if(j===0)add(z,a[0]);else if(q.n){add(z,a[0],3n);add(z,a[j],-1n); // a[j] is monomial, not positive weight; correct below
   // (2 - bit) = 2*constant - bit.
   add(z,a[0],-1n);
  }else {add(z,a[0]);add(z,a[j])}
 }return z
}
function raw(r,q){let z=zero();for(let i=0;i<N;i++)if(r.alive[i]&&active(q,key(i)))add(z,row(r,i),weight(q,key(i)));return z}
function bucketBuild(r){let a=Array.from({length:G},zero);for(let i=0;i<N;i++)if(r.alive[i])add(a[key(i)],row(r,i));return a}
function bucketQuery(a,q){let z=zero();for(let k=0;k<G;k++)if(active(q,k))add(z,a[k],weight(q,k));return z}
function top(z){return Array.from({length:D},(_,i)=>i).sort((a,b)=>z[a+1]>z[b+1]?-1:z[a+1]<z[b+1]?1:a-b).slice(0,2)}
function route(z){const t=top(z);return {mask:z[1]>=0n?1:2,idx:(t[0]+2*t[1])%d,neg:z[t[0]+1]<0n,t}}
function freeze(s,mask){A((s.mask&mask)===mask,"shrink");return {mask,data:s.data.map((a,g)=>mask>>g&1?a.map(v=>v.slice()):null)}}
function snapshot(s,epoch){let a=new Uint8Array(24+fields.length*dim*8),v=new DataView(a.buffer);A(s.mask===1||s.mask===2,"snapshot mask");v.setUint32(0,0x4d314d45,true);v.setUint32(4,epoch,true);v.setUint32(8,s.mask,true);let j=24;for(let x of s.data[s.mask===1?0:1])for(let z of x){A(z>=-(1n<<63n)&&z<(1n<<63n),"wide");v.setBigInt64(j,z,true);j+=8}return a}
function recover(a,epoch,mask){let v=new DataView(a.buffer,a.byteOffset,a.byteLength);if(v.getUint32(0,true)!==0x4d314d45||v.getUint32(4,true)!==epoch||v.getUint32(8,true)!==mask||a.length!==24+fields.length*dim*8)return null;let s=summary(mask),j=24;for(let x of s.data[mask===1?0:1])for(let k=0;k<dim;k++){x[k]=v.getBigInt64(j,true);j+=8}return s}
const rawPages=33,rawBytes=N*D/2+N/8;
function bucketRecordPages(k){
 // Two independently aligned half-streams of 32 records x 136B; each two pages.
 const off=(k%32)*dim*8,base=(k>>5)*2;return [...new Set([base+Math.floor(off/P),base+Math.floor((off+dim*8-1)/P)])]
}
function bucketQueryPages(mask){return [0,1,2,3].filter(p=>mask>>(p>>1)&1)}
const results=[];
for(const pattern of ["stable_then_one_expansion","frequent_expansion"]){
 // Same seed for paired schedules (identical initial weights and writer deltas);
 // query paths are adaptive from actual outputs, not future oracle.
 seed=0x218d8b15;const r=rawBank(),b=bucketBuild(r);
 let s=null,queryNow=q0,epoch=0,projectReads=1,projectWrites=0,rawScanReads=1,bucketReads=1+rawPages,bucketWrites=4,bucketCache=-1,rawVisits=0,buildOps=0,upOps=0,escapes=0,commonWriterPages=0,receipts=0,trace=[],checkpointBytes=0;
 for(let t=0;t<12;t++){
  if(t>0){const id=rnd(N),k=key(id),v=row(r,id),was=r.alive[id],now=t%4===0?0:1,newv=Array.from({length:D},()=>rnd(16)-8);
   const delta=[B(now)-v[0],...newv.map((z,j)=>B(now*z)-v[j+1])];if(s)upOps+=update(s,k,delta);add(b[k],delta);
   // All arms preserve exact raw backing for fallback. Count page-touch
   // writes (not measured writes), including liveness if changed.
   commonWriterPages+=D+Number(was!==now);receipts+=16+D;
   for(let p of bucketRecordPages(k)){if(p!==bucketCache)bucketReads++;bucketWrites++}
   r.alive[id]=now;for(let j=0;j<D;j++)r.set(id,j,newv[j]);epoch++
  }
  if(t===6){bucketCache=-1;let bytes=snapshot(s,epoch);checkpointBytes=bytes.length;projectWrites+=Math.ceil(bytes.length/P);projectReads+=Math.ceil(bytes.length/P);const mask=s.mask;s=null;s=recover(bytes.slice(),epoch,mask);A(s&&!recover(bytes,epoch+1,mask),"versioned restart")}
  if(pattern==="frequent_expansion"&&t>0||pattern==="stable_then_one_expansion"&&t===9)queryNow=wide;
  let y=s?query(s,queryNow):null,compiled=false;
  if(!y){const z=compileTarget(r,queryNow);s=z.s;y=z.y;buildOps+=z.ops;rawVisits+=z.visits;projectReads+=rawPages;compiled=true;escapes+=+(t>0)}
  const z=raw(r,queryNow),u=bucketQuery(b,queryNow);A(eq(y,z)&&eq(u,z),"exact projected and bucket outputs");A(z[0]>0n,"denominator");
  const pages=1+D*pop(queryNow.mask);rawScanReads+=pages;
  const bp=bucketQueryPages(queryNow.mask);bucketReads+=bp.length-Number(bp.includes(bucketCache));bucketCache=bp[0];
  const r0=route(y);if(compiled)s=freeze(s,r0.mask);else A(s.mask===queryNow.mask,"stable mask");
  const bit=1<<r0.idx;queryNow={mask:s.mask,p:r0.neg?0:bit,n:r0.neg?bit:0};
  trace.push({t,compiled,mask:s.mask,top:r0.t,residentBytes:24+6*dim*8})
 }
 // Any raw full-scan policy with a one-page persistent cache and bypass can
 // retain the liveness page across all 12 scans; exact optimal in that model
 // since each query requires all listed pages and at most one is resident; the restart loses one further hit.
 const rawBestScanReads=rawScanReads-10;
 results.push({pattern,rawBytes,rawStoredPages:34,projectReads,projectWrites,totalProjectionPages:projectReads+projectWrites,rawScanReads,rawBestScanReads,bucketReads,bucketWrites,totalBucketPages:bucketReads+bucketWrites,compiledRawSameProjectionPages:projectReads+projectWrites,commonWriterPageTouches:commonWriterPages,writerReceiptBytes:receipts,targetedTransientStateBytes:24+13*dim*8,broadInitialStateBytes:24+32*dim*8,broadExpansionStateBytes:24+52*dim*8,persistentStateBytes:24+6*dim*8,bucketSummaryBytes:G*dim*8,bucketStoredPages:4,checkpointBytes,escapes,buildOps,updateOps:upOps,rawCompileVisits:rawVisits,trace})
}
A(results[0].totalProjectionPages<results[0].totalBucketPages&&results[1].totalProjectionPages>results[1].totalBucketPages,"decisive comparison");
return {scope:"Synthetic adaptive exact dyadic attention, actual packed int4 raw columns and serialized projected checkpoint; targeted one-reader plus both possible future branch bases, disk bucket comparator (one persistent page, scratch bypass) and optimal raw sweep retention bound. Common backing writer touches/receipt separate; no physical I/O, latency, DLL, real model or global optimum.",results}
}
console.log(JSON.stringify(menuComparator(),null,2));
