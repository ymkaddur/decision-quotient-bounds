/* Adaptive exact moment-state attention on binary effective keys. */
function momentAttention(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},pop=x=>{let n=0;for(;x;x&=x-1)n++;return n},B=x=>BigInt(x),P=4096;
let seed=0x5ca78b13;function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const d=5,G=64,D=16,per=256,N=G*per,dim=D+1,rank=r=>Array.from({length:1<<d},(_,i)=>i).filter(i=>pop(i)<=r).length;
const sub=(x,m)=>((x&m)===m);
const fields=(r)=>Array.from({length:1<<d},(_,i)=>i).filter(i=>pop(i)<=r);
function keys(id){return Math.floor(id/per)}
function makeQuery(mask,plus,minus){A(!(plus&minus)&&pop(plus|minus)<=d,"query");return {mask,plus,minus}}
function active(q,k){return !!(q.mask>>(k>>d)&1)}
function wt(q,k){return 1n<<B(pop(k&q.plus)+pop(q.minus)-pop(k&q.minus))}
function terms(q){
 const J=q.plus|q.minus,out=[];
 for(let s=J;;s=(s-1)&J){
  let c=1n;for(let j=0;j<d;j++)if(J>>j&1){const neg=q.minus>>j&1;if(s>>j&1)c*=neg?-1n:1n;else c*=neg?2n:1n}out.push([s,c]);if(!s)break
 }return out
}
function zero(){return Array(dim).fill(0n)}
function fieldKey(g,s){return g+":"+s}
function makeState(r,mask,epoch=0){const values=new Map();for(let g=0;g<2;g++)if(mask>>g&1)for(const s of fields(r))values.set(fieldKey(g,s),zero());return {r,mask,epoch,values}}
function addDelta(st,k,delta){let ops=0;const g=k>>d;if(st.mask>>g&1)for(const s of fields(st.r))if(sub(k,s)){let z=st.values.get(fieldKey(g,s));for(let j=0;j<dim;j++){z[j]+=delta[j];ops++}}return ops}
function compile(records,r,mask,epoch=0){let s=makeState(r,mask,epoch),ops=0;for(let id=0;id<N;id++)if(records.alive[id]){let v=Array.from({length:D},(_,j)=>B(records.get(id,j)));ops+=addDelta(s,keys(id),[1n,...v])}return {s,ops}}
function project(st,r,mask){A(r<=st.r&&(mask&st.mask)===mask,"menu expansion");let s=makeState(r,mask,st.epoch);for(const [k,v] of s.values)s.values.set(k,st.values.get(k).slice());return s}
function read(st,q){if((q.mask&st.mask)!==q.mask||pop(q.plus|q.minus)>st.r)return null;let z=zero(),ops=0;for(let g=0;g<2;g++)if(q.mask>>g&1)for(const [s,c] of terms(q)){let v=st.values.get(fieldKey(g,s));for(let j=0;j<dim;j++){z[j]+=c*v[j];ops+=2}}
 A(z[0]>0n,"nonempty mask");return {z,ops}}
function raw(q,records,track=false){
 let z=zero(),visits=0,pages=new Set();for(let id=0;id<N;id++){let k=keys(id);if(!active(q,k))continue;if(track)pages.add("alive:"+Math.floor(id/8/P));if(!records.alive[id])continue;let w=wt(q,k);z[0]+=w;for(let j=0;j<D;j++){if(track)pages.add(j+":"+Math.floor(id/2/P));z[j+1]+=w*B(records.get(id,j))}visits++}
 A(z[0]>0n,"raw empty");return {z,visits,pages:pages.size}
}
// Raw coordinate columns, actually packed into signed int4 nibbles.
function bank(kind){
 const cols=Array.from({length:D},()=>new Uint8Array(N/2)),alive=new Uint8Array(N);alive.fill(1);
 const r={cols,alive,get(i,j){return ((this.cols[j][i>>1]>>(4*(i&1)))&15)-8},set(i,j,v){A(v>=-8&&v<=7,"int4");let sh=4*(i&1);this.cols[j][i>>1]=(this.cols[j][i>>1]&~(15<<sh))|((v+8)<<sh)}};
 for(let i=0;i<N;i++)for(let j=0;j<D;j++)r.set(i,j,kind==="uniform"?rng(16)-8:kind==="duplicate_keys"?((keys(i)*5+j*3)%16)-8:kind==="zero"?0:rng(16)-8);
 return r
}
function sameRatio(a,b){return a.length===b.length&&a.every((v,i)=>i===0||v*b[0]===b[i]*a[0])}
const abs=x=>x<0n?-x:x;
function top(z){return Array.from({length:D},(_,i)=>i).sort((a,b)=>z[a+1]>z[b+1]?-1:z[a+1]<z[b+1]?1:a-b).slice(0,2)}
function route(z){const t=top(z);return {branch:z[1]>=0n?1:2,next:(t[0]+2*t[1])%d,negative:z[t[0]+1]<0n,top:t}}
function checkpoint(s){
 // Header: magic, r, mask, epoch, count and reserved. Body signed 64-bit words.
 const bytes=new Uint8Array(24+s.values.size*dim*8),v=new DataView(bytes.buffer);
 v.setUint32(0,0x4d314d4f,true);v.setUint32(4,s.r,true);v.setUint32(8,s.mask,true);v.setUint32(12,s.epoch,true);v.setUint32(16,s.values.size,true);
 let off=24;for(const row of s.values.values())for(const x of row){A(x>=-(1n<<63n)&&x<(1n<<63n),"checkpoint overflow");v.setBigInt64(off,x,true);off+=8}
 // Non-cryptographic checksum, only accidental corruption detection.
 let h=2166136261>>>0;for(let i=24;i<bytes.length;i++)h=Math.imul(h^bytes[i],16777619)>>>0;v.setUint32(20,h,true);
 return bytes
}
function restore(bytes,epoch,r,mask){
 const v=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength);
 if(bytes.length<24||v.getUint32(0,true)!==0x4d314d4f||v.getUint32(4,true)!==r||v.getUint32(8,true)!==mask||v.getUint32(12,true)!==epoch)return null;
 let s=makeState(r,mask,epoch);if(v.getUint32(16,true)!==s.values.size||bytes.length!==24+s.values.size*dim*8)return null;
 let h=2166136261>>>0;for(let i=24;i<bytes.length;i++)h=Math.imul(h^bytes[i],16777619)>>>0;if(h!==v.getUint32(20,true))return null;
 let off=24;for(const row of s.values.values())for(let j=0;j<dim;j++){row[j]=v.getBigInt64(off,true);off+=8}return s
}
function momentsBytes(st){return checkpoint(st).length}
let transformChecks=0,rankChecks=0,probeChecks=0;
function matRank(R){
 // Fraction-free rational row elimination, exact BigInt.
 R=R.map(a=>a.map(B));let k=0;
 for(let j=0;j<R[0].length&&k<R.length;j++){let i=R.findIndex((a,i)=>i>=k&&a[j]!==0n);if(i<0)continue;[R[k],R[i]]=[R[i],R[k]];
  for(let i=k+1;i<R.length;i++)if(R[i][j]){let a=R[k][j],b=R[i][j];for(let z=j;z<R[i].length;z++)R[i][z]=a*R[i][z]-b*R[k][z]}
  k++
 }return k
}
for(let n=1;n<=5;n++)for(let r=0;r<=n;r++){
 const S=Array.from({length:1<<n},(_,i)=>i).filter(i=>pop(i)<=r);
 const W=S.map(s=>Array.from({length:1<<n},(_,x)=>1n<<B(pop(s&x))));
 const Mon=S.map(s=>Array.from({length:1<<n},(_,x)=>+sub(x,s)));
 A(matRank(W)===S.length&&matRank(Mon)===S.length,"rank");rankChecks++;
 for(const j of S)for(let neg=j;;neg=(neg-1)&j){
  const q=makeQuery(1,j^neg,neg);for(let x=0;x<1<<n;x++){
   const v=terms(q).reduce((a,[s,c])=>a+(sub(x,s)?c:0n),0n);A(v===wt(q,x),"mobius expansion");transformChecks++
  }if(!neg)break
 }
 if(r<n){
  const J=(1<<(r+1))-1,delta=Array.from({length:1<<n},(_,x)=>x&~J?0n:pop(x)&1?-1n:1n);
  for(const s of S)A(delta.reduce((z,v,x)=>z+(sub(x,s)?v:0n),0n)===0n,"kernel");
  const witness=delta.reduce((z,v,x)=>z+v*(1n<<B(pop(x&J))),0n);A(abs(witness)===1n,"new query sees hidden interaction")
 }
}
// Probe insertion: exact rational recovery of denominator from two distinct values
// when both probes legally supply the same known positive weight.
for(let M=1;M<=8;M++)for(let N=-8;N<=8;N++)for(let w=1;w<=4;w++){
 let v=N===0?1:0; // guaranteed v != N/M
 // y=N/M, y'=(N+w*v)/(M+w); verify w*(v-y')/(y'-y)=M
 const num=B(w)*(B(v)*B(M+w)-B(N+w*v))*B(M),den=B(N+w*v)*B(M)-B(N)*B(M+w);
 A(den!==0n&&num===B(M)*den,"probe mass");probeChecks++
}
const cases=[];
for(const kind of ["uniform","duplicate_keys","zero"]){
 const rec=bank(kind),start=compile(rec,2,3),initialBytes=momentsBytes(start.s),rawPages=D*Math.ceil((N/2)/P)+Math.ceil((N/8)/P),metadataPages=1;
 let s=start.s,queries=[],eventBytes=0,rawTerms=0,compiledOps=0,updateOps=0,rawReadPages=0,cachePages=0,rawColCache=new Set(),rawColLRU=[];
 // Strong raw columns LRU with 1 page capacity. Keys fixed by slot id, same
 // packed layout in all raw arms; use a public deterministic scan order.
 function pagesFor(q){let a=[];for(let g=0;g<2;g++)if(q.mask>>g&1){
  // liveness bitset is one page; all values of half are exactly one page per column.
  if(!a.includes("alive:0"))a.push("alive:0");for(let j=0;j<D;j++)a.push(j+":"+g)
 }return a}
 function lru(q){let reads=0;for(const p of pagesFor(q)){if(!rawColCache.has(p)){reads++;if(rawColCache.size){rawColCache.delete(rawColLRU.shift())}rawColCache.add(p);rawColLRU.push(p)}}return reads}
 let q=makeQuery(3,3,0),chosen=0,checkpointPages=0,restorePages=0,staleRejected=false,tamperRejected=false,fallbackPages=0,recompileOps=0,afterShrinkBytes=0,projectionQueries=0,bucketReads=0;
 // Same public writer receipts for all arms, containing id/epoch old/new values.
 // Writer is trusted to supply exact delta; reference verifies from original.
 for(let t=0;t<12;t++){
  if(t===6){const bytes=checkpoint(s);checkpointPages+=Math.ceil(bytes.length/P);s=restore(bytes.slice(),s.epoch,s.r,s.mask);A(s,"restore");
   restorePages+=Math.ceil(bytes.length/P);staleRejected=restore(bytes,s.epoch+1,s.r,s.mask)===null;const bad=bytes.slice();bad[bad.length-1]^=1;tamperRejected=restore(bad,s.epoch,s.r,s.mask)===null;A(staleRejected&&tamperRejected,"checkpoint rejection")
  }
  if(t>0){const id=rng(N),old=Array.from({length:D},(_,j)=>rec.get(id,j)),was=rec.alive[id],now=t%4!==0?1:0,next=Array.from({length:D},()=>rng(16)-8);
   // Exact 4-bit values, fixed key slot. Receipt modeled 16 B identity/version/presence + old/new packed values.
   eventBytes+=16+D;const delta=[B(now-was),...next.map((v,j)=>B(now*v-was*old[j]))];
   updateOps+=addDelta(s,keys(id),delta);s.epoch++;
   rec.alive[id]=now;for(let j=0;j<D;j++)rec.set(id,j,next[j]);
   // Writer updates backing pages; reference caches must invalidate affected columns
   // and liveness page. Write traffic counted separately by event model.
   const g=keys(id)>>d;for(const p of pagesFor(makeQuery(1<<g,0,0)))if(rawColCache.has(p)){rawColCache.delete(p);rawColLRU=rawColLRU.filter(x=>x!==p)}
  }
  // Public branch expansion after t=9: the reader is outside the retained mask
  // and degree. Recompile from exact raw data, no stale zero substitution.
  if(t===9)q=makeQuery(3,7,0);
  let y=read(s,q),ref=raw(q,rec,true);rawTerms+=ref.visits;rawReadPages+=ref.pages;cachePages+=lru(q);
  const oldMask=s.mask;let escaped=false;
  if(!y){escaped=true;fallbackPages+=rawPages;const z=compile(rec,3,3,s.epoch);s=z.s;recompileOps+=z.ops;y=read(s,q)}
  A(y&&sameRatio(y.z,ref.z)&&y.z.every((v,i)=>v===ref.z[i]),"normalized native reference");
  A(JSON.stringify(top(y.z))===JSON.stringify(top(ref.z)),"tie order");compiledOps+=y.ops;projectionQueries++;
  const r=route(y.z);
  // A read/write composition: actual output determines next query and mask.
  if(t===0){chosen=r.branch;s=project(s,1,chosen);afterShrinkBytes=momentsBytes(s)}
  if(t===9){chosen=r.branch;s=project(s,1,chosen)}
  const bit=1<<r.next;q=makeQuery(chosen,r.negative?0:bit,r.negative?bit:0);
  queries.push({t,mask:oldMask,escaped,top:r.top,degree:s.r,retainedBytes:momentsBytes(s),rawPages:ref.pages,rawTerms:ref.visits})
 }
 // A competent raw compiler may construct exactly the same projected state.
 // This is an equality comparator, not a purported advantage against it.
 const rawPayload=N*D/2+N/8,fullBucketBytes=24+G*dim*8;
 // Page IO model: first compile from full raw, later recompile on expansion,
 // checkpoint/restore separate. Common manifest counted once in every arm.
 const projectionReadPages=metadataPages+rawPages+fallbackPages+restorePages;
 cases.push({kind,rows:N,rawPayloadBytes:rawPayload,rawStoredPages:metadataPages+rawPages,initialMomentBytes:initialBytes,afterShrinkBytes,fullBucketBytes,metadataBytes:24,projectionReadPages,projectionWritePages:checkpointPages,rawScanReadPages:metadataPages+rawReadPages,rawLRUReadPages:metadataPages+cachePages,compiledRawSameReadPages:projectionReadPages,compiledRawSameWritePages:checkpointPages,constructionOps:start.ops,recompileOps,updateOps,compiledOps,rawTerms,projectionQueries,fallbackPages,checkpointPages,restorePages,writerReceiptBytes:eventBytes,staleRejected,tamperRejected,queries})
}
// Universal finite-domain lower bound, choose independent key columns indexed by
// subsets of size <=r; for d=3,r=1, 4 binary values yield 16 distinct observations.
const K=fields(1).filter(x=>x<8);let signatures=new Set();for(let a=0;a<2**K.length;a++){
 const sig=K.map(q=>K.reduce((s,k,j)=>s+((a>>j&1)*(2**pop(k&q))),0));signatures.add(sig.join(","))
}A(signatures.size===2**K.length,"injectivity");
return {scope:"Exact integer/dyadic softmax control with binary effective keys, fixed public masks, adaptive queries and authenticated-delta assumption. Actual packed int4 raw columns and serialized moment checkpoint; modeled 4KiB pages, not native GGML/FP/H2D/latency. Full raw-derived compiler comparator ties projection; writer backing updates/verification external and receipt charged; not physical timing.",rankChecks,transformChecks,probeChecks,lowerSignatures:signatures.size,lowerRank:K.length,cases};
}
console.log(JSON.stringify(momentAttention(),null,2));
