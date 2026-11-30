/* Versioned anchor and last-write certificates for blind writer updates. */
function blindWriter(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},L=-8,U=7,P=4096,TILE=8192,NT=4,N=TILE*NT,Q=6,T=20,CAP=4096;
let seed=0x9fe5a12b;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function bounds(anchor,n,k,last){
 A(k>=0&&k<=n,"count");
 return [Math.max((n-k)*L,anchor-k*U)+last,Math.min((n-k)*U,anchor-k*L)+last]
}
// Independent exhaustive small-domain support: enumerate original assignments,
// condition on original sum, then overwrite any chosen subset with new constants.
let intervalChecks=0,enumerated=0;
for(let n=1;n<=4;n++){
 const lo=-2,hi=2,worlds=[];function go(v){if(v.length===n){worlds.push(v);return}for(let a=lo;a<=hi;a++)go(v.concat(a))}go([]);
 for(let mask=0;mask<1<<n;mask++){
  let k=0;for(let j=0;j<n;j++)k+=mask>>j&1;
  let M=new Map();for(let x of worlds){let s=x.reduce((a,b)=>a+b,0),z=x.reduce((a,b,j)=>a+((mask>>j&1)?1:b),0);let r=M.get(s)??[Infinity,-Infinity];r[0]=Math.min(r[0],z);r[1]=Math.max(r[1],z);M.set(s,r);enumerated++}
  for(let [s,r] of M){let a=[Math.max((n-k)*lo,s-k*hi)+k,Math.min((n-k)*hi,s-k*lo)+k];A(a.join()===r.join(),"anchor support");intervalChecks++}
 }
}
class Raw{
 constructor(kind,layout){this.layout=layout;this.cols=Array.from({length:NT},()=>layout==='columns'?[new Uint8Array(P),new Uint8Array(P)]:new Uint8Array(TILE));for(let i=0;i<N;i++){let p=i%TILE;for(let d=0;d<2;d++){let x=kind==="stable"?rnd(5)+1:kind==="near"?((p&1)?-this.get(i-1,d):rnd(15)-7):rnd(16)-8;this.set(i,d,x)}}}
 get(i,d){let p=i%TILE;if(this.layout==='compact')return ((this.cols[Math.floor(i/TILE)][p]>>(4*d))&15)-8;let a=this.cols[Math.floor(i/TILE)][d];return ((a[p>>1]>>(4*(p&1)))&15)-8}
 set(i,d,v){A(v>=L&&v<=U,"int4");let p=i%TILE;if(this.layout==='compact'){let a=this.cols[Math.floor(i/TILE)],s=4*d;a[p]=(a[p]&~(15<<s))|((v+8)<<s);return}let a=this.cols[Math.floor(i/TILE)][d],s=4*(p&1);a[p>>1]=(a[p>>1]&~(15<<s))|((v+8)<<s)}
 tile(i){let z=[0,0];for(let j=0;j<TILE;j++)for(let d=0;d<2;d++)z[d]+=this.get(i*TILE+j,d);return z}
}
const coeff=Array.from({length:Q},(_,q)=>Array.from({length:3},(_,s)=>Array.from({length:NT*2},(_,j)=>((q*7+s*11+j*5)%9)-4)));
function C(q,s,i,d){return q===Q?((s*11+i*7+d*3)%9)-4:coeff[q][s][2*Math.floor(i/TILE)+d]}
function native(r,q){let z=[0,0,0];for(let i=0;i<N;i++)for(let d=0;d<2;d++){let x=r.get(i,d);for(let s=0;s<3;s++)z[s]+=C(q,s,i,d)*x}return {scores:z,top:[0,1,2].sort((a,b)=>z[b]-z[a]||a-b).slice(0,2)}}
function fresh(){return Array.from({length:NT},()=>({anchor:[0,0],sum:[0,0],last:new Map()}))}
const bytes=S=>24+NT*12+4*S.reduce((a,t)=>a+t.last.size,0),residentBytes=S=>bytes(S)+8*NT;
function snapshot(S,epoch,contract){
 const b=new Uint8Array(bytes(S)),v=new DataView(b.buffer);v.setUint32(0,0x4d314257,true);v.setUint32(4,epoch,true);v.setUint32(8,NT,true);v.setUint32(12,TILE,true);v.setUint32(16,contract,true);let j=24;
 for(const t of S){v.setInt32(j,t.anchor[0],true);v.setInt32(j+4,t.anchor[1],true);v.setUint32(j+8,t.last.size,true);j+=12;for(let [id,x] of t.last){v.setUint16(j,id,true);v.setUint8(j+2,(x[0]+8)|((x[1]+8)<<4));j+=4}}
 let h=2166136261>>>0;for(let i=24;i<b.length;i++)h=Math.imul(h^b[i],16777619)>>>0;v.setUint32(20,h,true);return b
}
function restore(b,epoch,contract){if(b.length<24+NT*12||b.length>CAP)return null;const v=new DataView(b.buffer,b.byteOffset,b.byteLength);if(v.getUint32(0,true)!==0x4d314257||v.getUint32(4,true)!==epoch||v.getUint32(8,true)!==NT||v.getUint32(12,true)!==TILE||v.getUint32(16,true)!==contract)return null;
 let h=2166136261>>>0;for(let i=24;i<b.length;i++)h=Math.imul(h^b[i],16777619)>>>0;if(h!==v.getUint32(20,true))return null;
 let S=fresh(),j=24;for(let t of S){if(j+12>b.length)return null;t.anchor=[v.getInt32(j,true),v.getInt32(j+4,true)];let n=v.getUint32(j+8,true);j+=12;if(n>TILE||j+4*n>b.length)return null;for(let k=0;k<n;k++){let id=v.getUint16(j,true),a=v.getUint8(j+2);j+=4;if(id>=TILE||t.last.has(id))return null;let x=[(a&15)-8,(a>>4)-8];t.last.set(id,x);for(let d=0;d<2;d++)t.sum[d]+=x[d]}}
 return j===b.length?S:null
}
function make(kind,layout){let r=new Raw(kind,layout),updates=[];
 for(let t=0;t<T;t++){let n=t===0?0:kind==="bulk"&&t===7?1050:kind==="stable"?6:12;let E=[];for(let j=0;j<n;j++){let i=kind==="stable"?rnd(16):kind==="bulk"&&t===7?j:rnd(N);E.push({i,v:[rnd(16)-8,rnd(16)-8]})}updates.push(E.sort((a,b)=>a.i-b.i))}return {r,updates}
}
const cases=[];
for(let kind of ["stable","near","bulk"])for(let layout of ["columns","compact"])for(let policy of ["anchor","eager","oldCache","oldReceipt","rawSweep"]){
 seed=0x218d8b15;const {r,updates}=make(kind,layout),contract=0x00020400+(layout==="compact"?16:0)+["anchor","eager","oldCache","oldReceipt","rawSweep"].indexOf(policy);let S=fresh(),epoch=0,q=0,cacheHits=0,cacheEvictions=0,idealSweepReads=1,checkpointBytes=0,reads=1,writes=0,writerTouches=0,writerReceiptBytes=0,oldReads=0,buildTerms=0,queryTerms=0,refreshes=0,capacityRefreshes=0,ledgerWrites=0,peakBytes=0,partialCertificates=0,stale=0,corrupt=0,trace=[],rawCache=-1,verifyTerms=0;
 const compiled=policy!=="rawSweep";
 function refresh(i){reads+=2;let a=r.tile(i);buildTerms+=2*TILE;S[i]={anchor:a,sum:[0,0],last:new Map()};if(policy==="oldCache"&&kind==="stable"&&i===0){for(let j=0;j<16;j++)S[i].last.set(j,[r.get(j,0),r.get(j,1)]);buildTerms+=32}refreshes++}
 function interval(i,d){const t=S[i];return policy==="anchor"?bounds(t.anchor[d],TILE,t.last.size,t.sum[d]):[t.anchor[d],t.anchor[d]]}
 function compare(q,a,b){let l=0,h=0;for(let i=0;i<NT;i++)for(let d=0;d<2;d++){let c=coeff[q][a][2*i+d]-coeff[q][b][2*i+d],[x,y]=interval(i,d);l+=Math.min(c*x,c*y);h+=Math.max(c*x,c*y);queryTerms+=2}return [l,h]}
 function decide(q){let order=[0,1,2];const middle=s=>{let v=0;for(let i=0;i<NT;i++)for(let d=0;d<2;d++){let [l,h]=interval(i,d);v+=coeff[q][s][2*i+d]*(l+h)}return v};
  order.sort((a,b)=>middle(b)-middle(a)||a-b);
  for(let i=0;i<2;i++)for(let j=i+1;j<3;j++){let a=order[i],b=order[j],[l,h]=compare(q,a,b);if(l<Number(a>b))return null}
  return order.slice(0,2)
 }
 if(compiled)for(let i=0;i<NT;i++)refresh(i);
 for(let t=0;t<T;t++){
  let touched=new Set(),r0=reads,oldPages=new Set();
  for(let {i,v} of updates[t]){
   const tile=Math.floor(i/TILE),id=i%TILE,old=[r.get(i,0),r.get(i,1)]; // environment writer; only old arms receive old values
   let oldPaid=null;const pages=layout==="columns"?[2*tile,2*tile+1]:[2*tile+Math.floor(id/P)];
   for(let p of pages)touched.add(p);
   if(policy==="oldCache"){
    let prior=S[tile].last.get(id);
    if(prior){A(prior.join()===old.join(),"old cache");cacheHits++;oldPaid=prior}
    else {for(let p of pages)if(!oldPages.has(p)){oldPages.add(p);oldReads++;reads++}oldPaid=old}
    // Batch is declared before processing and sorted by id, so at most the
    // two column pages of the current tile need be held by the writer reader.
    // Model optimistic per-page grouped acquisition.
    if(!prior&&residentBytes(S)+4>CAP){const victim=S.find(x=>x.last.size);A(victim,"cache victim");victim.last.delete(victim.last.keys().next().value);cacheEvictions++}
    S[tile].last.set(id,v.slice());
   }
   for(let d=0;d<2;d++)r.set(i,d,v[d]);epoch++;
   writerReceiptBytes+=policy==="oldReceipt"?13:12;
   if(policy==="oldReceipt"||policy==="oldCache"){let prev=policy==="oldReceipt"?old:oldPaid;A(prev,"old receipt or paid cache");for(let d=0;d<2;d++)S[tile].anchor[d]+=v[d]-prev[d]}
   if(policy==="anchor"){
    let a=S[tile],prev=a.last.get(id);
    if(!prev&&residentBytes(S)+4>CAP){refresh(tile);capacityRefreshes++}
    else{if(prev)for(let d=0;d<2;d++)a.sum[d]-=prev[d];a.last.set(id,v.slice());for(let d=0;d<2;d++)a.sum[d]+=v[d];ledgerWrites++}
   }
   if(compiled){A(residentBytes(S)<=CAP,"resident");peakBytes=Math.max(peakBytes,residentBytes(S))}
  }
  writerTouches+=touched.size;if(touched.has(rawCache))rawCache=-1;
  if(policy==="eager")for(let i=0;i<NT;i++)if(touched.has(2*i)||touched.has(2*i+1))refresh(i);
  if(t===10){rawCache=-1;if(compiled){let b=snapshot(S,epoch,contract);checkpointBytes=b.length;A(residentBytes(S)<=CAP&&b.length<=CAP,"ckpt");writes++;reads++;S=restore(b.slice(),epoch,contract);A(S,"restore");stale+=+(restore(b,epoch+1,contract)===null);let z=b.slice();z[z.length-1]^=1;corrupt+=+(restore(z,epoch,contract)===null);A(stale===1&&corrupt===1,"checkpoint")}}
  if(t===15)q=Q;
  let got,method,prior=refreshes;
  if(policy==="rawSweep"){
   reads+=2*NT-Number(rawCache>=0);idealSweepReads+=2*NT-Number(t!==0&&t!==10);rawCache=0;got=native(r,q).top;queryTerms+=6*N;method="raw"
  }else if(q===Q){
   // Pay all columns, fuse current full score and anchor refresh in one scan.
   let z=[0,0,0];
   for(let i=0;i<NT;i++){reads+=2;let a=[0,0];for(let j=0;j<TILE;j++)for(let d=0;d<2;d++){let id=i*TILE+j,x=r.get(id,d);a[d]+=x;for(let s=0;s<3;s++)z[s]+=C(q,s,id,d)*x}
    S[i]={anchor:a,sum:[0,0],last:policy==='oldCache'?S[i].last:new Map()};refreshes++;buildTerms+=2*TILE;queryTerms+=6*TILE}
   got=[0,1,2].sort((a,b)=>z[b]-z[a]||a-b).slice(0,2);method="fallback"
  }else{
   got=decide(q);
   while(!got){let best=-1,w=-1;for(let i=0;i<NT;i++){let a=interval(i,0),b=interval(i,1),v=a[1]-a[0]+b[1]-b[0];if(v>w){w=v;best=i}}A(w>0,"exact should decide");refresh(best);got=decide(q)}
   method=refreshes===prior?"retained":"refined";
   partialCertificates+=+(policy==="anchor"&&S.some(x=>x.last.size>0)&&method==="retained")
  }
  const ref=native(r,q);verifyTerms+=6*N;A(got.join()===ref.top.join(),"native top2");
  if(compiled){for(let i=0;i<NT;i++){let v=r.tile(i);for(let d=0;d<2;d++){let [l,h]=interval(i,d);A(l<=v[d]&&v[d]<=h,"true bounds")}}}
  trace.push({t,q,top:got,method,reads:reads-r0,bytes:compiled?residentBytes(S):0});
  q=(q+1+got[0]*2+got[1])%Q
 }
 cases.push({kind,layout,policy,reads,writes,totalPages:reads+writes,writerTouches,writerReceiptBytes,oldReads,cacheHits,cacheEvictions,idealSweepReads:policy==="rawSweep"?idealSweepReads:null,buildTerms,queryTerms,refreshes,capacityRefreshes,ledgerWrites,peakBytes,checkpointBytes,partialCertificates,stale,corrupt,logicalRawBytes:2*P*NT,storedPages:2*NT,modeledScratchPages:2,verifyTerms,trace})
}
for(let kind of ["stable","near","bulk"]){let z=cases.filter(x=>x.kind===kind);A(z.every(x=>JSON.stringify(x.trace.map(t=>[t.q,t.top]))===JSON.stringify(z[0].trace.map(t=>[t.q,t.top]))),"same schedule")}
return {scope:"Synthetic exact int4 coordinate-column bank, mutable anchor and last-write ledger, adaptive ordered top2 with stable ties, same public writer events across all arms. New-only receipts vs exact old-value cache (known hot set only for stable bank) and old/new receipts; actual column and compact layout, equal demand/event sequence; old-cache preserves paid cached values across off-menu full scan; resident cap includes 32B aggregate accumulators beyond serialized snapshot; raw sweep fixed cache and optimistic one-page lower bound. Actual packed columns and checkpoint; modeled page transfers/touches, no physical H2D/latency. Source writer trusted and versioned; authentication and actual RMW price external.",intervalChecks,enumerated,cases};
}
console.log(JSON.stringify(blindWriter(),null,2));
