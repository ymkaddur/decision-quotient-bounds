/* Mutable lazy sign-fiber compiler with exact aggregate certificates. */
function lazySignCompiler(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},P=4096,N=16384,TILE=8192,NT=N/TILE,Q=6,PAT=16,T=18;
let seed=0x5ca78b13;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const parity=s=>{let p=0;for(;s;s&=s-1)p^=1;return p},ext=s=>s|(parity(s)<<7);
function code(s,mode){
 const b=j=>s>>j&1;
 return mode==="xor"?[(b(0)^b(1))|((b(2)^b(3))<<1)|((b(4)^b(5))<<2),b(0)|(b(2)<<1)|(b(4)<<2)|(b(6)<<3)]:[b(0)|(b(2)<<1)|(b(4)<<2),b(1)|(b(3)<<1)|(b(5)<<2)|(b(6)<<3)]
}
function decode(a,b,mode){let x=b&1,y=b>>1&1,z=b>>2&1,t=b>>3&1;
 if(mode==="raw")return (a&1)|((b&1)<<1)|((a>>1&1)<<2)|((b>>1&1)<<3)|((a>>2&1)<<4)|((b>>2&1)<<5)|(t<<6);
 return x|((x^(a&1))<<1)|(y<<2)|((y^(a>>1&1))<<3)|(z<<4)|((z^(a>>2&1))<<5)|(t<<6)
}
for(let s=0;s<128;s++)for(let mode of ["xor","raw"])A(decode(...code(s,mode),mode)===s,"roundtrip");
const C=Array.from({length:Q+1},(_,q)=>Array.from({length:PAT},(_,i)=>Array.from({length:8},(_,j)=>{
 if(q===0||q===1||q===4)return j>=6?0:((q+1)*((i*3+(j>>1)*5)%11-5));
 if(q===3)return j===i%8?7:0;
 return ((i*11+q*7+j*3)%23)-11
})));
function dot(s,q,p){let x=ext(s);return C[q][p].reduce((z,c,j)=>z+((x>>j&1)?-c:c),0)}
const V=Array.from({length:Q+1},(_,q)=>Array.from({length:PAT},(_,p)=>Array.from({length:128},(_,s)=>dot(s,q,p))));
const tables={};let supportChecks=0;
for(let mode of ["xor","raw"])tables[mode]=Array.from({length:Q+1},(_,q)=>Array.from({length:PAT},(_,p)=>Array.from({length:8},(_,a)=>{
 let values=[];for(let s=0;s<128;s++)if(code(s,mode)[0]===a)values.push(V[q][p][s]);
 let lo=Math.min(...values),hi=Math.max(...values);
 // Independent reconstruction from every suffix value.
 const z=Array.from({length:16},(_,b)=>dot(decode(a,b,mode),q,p));A(lo===Math.min(...z)&&hi===Math.max(...z),"support");supportChecks++;return [lo,hi]
})));
const coarse=Array.from({length:Q+1},(_,q)=>Array.from({length:PAT},(_,p)=>[Math.min(...V[q][p]),Math.max(...V[q][p])]));
class Stream{constructor(bits,n){this.bits=bits;this.data=new Uint8Array(Math.ceil(bits*n/8))}set(i,v){let x=i*this.bits;for(let j=0;j<this.bits;j++,x++)this.data[x>>3]=(this.data[x>>3]&~(1<<(x&7)))|((v>>j&1)<<(x&7))}get(i){let x=i*this.bits,z=0;for(let j=0;j<this.bits;j++,x++)z|=((this.data[x>>3]>>(x&7))&1)<<j;return z}}
function makeBank(kind,mode){
 const s=new Stream(7,N),tiles=Array.from({length:NT},()=>[new Stream(3,TILE),new Stream(4,TILE)]);
 function put(i,v){s.set(i,v);let [a,b]=code(v,mode);tiles[Math.floor(i/TILE)][0].set(i%TILE,a);tiles[Math.floor(i/TILE)][1].set(i%TILE,b)}
 for(let i=0;i<N;i++){let x=rnd(128);if(kind==="paired_cancellation")x=(x&85)|((~x&21)<<1);put(i,x)}
 return {s,tiles,put}
}
function state(epoch=0,contract=0){return {epoch,contract,tiles:Array.from({length:NT},()=>({mode:0,lo:Array(Q).fill(0),hi:Array(Q).fill(0)}))}}
function snapshot(s){
 const b=new Uint8Array(24+NT*(4+Q*16)),v=new DataView(b.buffer);v.setUint32(0,0x4d315343,true);v.setUint32(4,s.epoch,true);v.setUint32(8,NT,true);v.setUint32(12,Q,true);v.setUint32(16,s.contract,true);let i=24;
 for(let a of s.tiles){v.setUint32(i,a.mode,true);i+=4;for(let q=0;q<Q;q++){v.setBigInt64(i,BigInt(a.lo[q]),true);v.setBigInt64(i+8,BigInt(a.hi[q]),true);i+=16}}
 let h=2166136261>>>0;for(let j=24;j<b.length;j++)h=Math.imul(h^b[j],16777619)>>>0;v.setUint32(20,h,true);return b
}
function restore(b,epoch,contract){let v=new DataView(b.buffer,b.byteOffset,b.byteLength);if(b.length!==24+NT*(4+Q*16)||v.getUint32(0,true)!==0x4d315343||v.getUint32(4,true)!==epoch||v.getUint32(8,true)!==NT||v.getUint32(12,true)!==Q||v.getUint32(16,true)!==contract)return null;let h=2166136261>>>0;for(let j=24;j<b.length;j++)h=Math.imul(h^b[j],16777619)>>>0;if(h!==v.getUint32(20,true))return null;
 let s=state(epoch,contract),i=24;for(let a of s.tiles){a.mode=v.getUint32(i,true);if(a.mode>2)return null;i+=4;for(let q=0;q<Q;q++){a.lo[q]=Number(v.getBigInt64(i,true));a.hi[q]=Number(v.getBigInt64(i+8,true));if(!Number.isSafeInteger(a.lo[q])||!Number.isSafeInteger(a.hi[q])||a.lo[q]>a.hi[q])return null;i+=16}}return s
}
const base=Array.from({length:Q+1},(_,q)=>{let l=0,h=0;for(let i=0;i<TILE;i++){let b=coarse[q][i%PAT];l+=b[0];h+=b[1]}return [l,h]});
const packedSupport={};
for(const mode of ["xor","raw"]){
 const a=new Int16Array(Q*PAT*8*2);
 for(let q=0;q<Q;q++)for(let p=0;p<PAT;p++)for(let x=0;x<8;x++){
  const [l,h]=tables[mode][q][p][x],i=((q*PAT+p)*8+x)*2;A(l>=-32768&&h<32768,"table overflow");a[i]=l;a[i+1]=h
 }
 packedSupport[mode]=a
}
const support=(mode,q,p,x)=>{const a=packedSupport[mode],i=((q*PAT+p)*8+x)*2;return [a[i],a[i+1]]};
const cases=[];
for(let kind of ["paired_cancellation","uniform","mixed_menu"])for(let policy of ["xor","raw","full","compact","sweep"]){
 seed=0x218d8b15;const mode=policy==="xor"?"xor":"raw",contract=mode==="xor"?0x584f5201:0x52415701,r=makeBank(kind,mode),s0=state(0,contract);let s=s0;
 let exactDotTerms=0,tableRebuilds=0,crossContractRejected=0,reads=1,writes=0,compileOps=0,writerOps=0,queryOps=0,writerTouches=0,receiptBytes=0,certified=0,exactCompiles=0,prefixCompiles=0,invalidations=0,rawTerms=0,stale=0,checks=0,trace=[],stagePages=0,epoch=0;
 // Stream prefix/suffix independently page-aligned per tile. The compact
 // raw native sweep of all seeds touches 4 pages; no extra per-row index.
 // State <=224B; one persistent page. Scratch can stream <=2 raw pages.
 // If a prefix is read then immediately refined, its buffer can be reused
 // within the same stage, but not after eviction at boundary.
 let scratch=new Set(),peakScratchPages=0,evictedScratch=0;function acquire(k){if(scratch.has(k)){scratch.delete(k);scratch.add(k);return}if(scratch.size===2){scratch.delete(scratch.values().next().value);evictedScratch++}scratch.add(k);reads++;stagePages++;peakScratchPages=Math.max(peakScratchPages,scratch.size)}
 function load(i,m,extra=-1){
  let lo=Array(Q).fill(0),hi=Array(Q).fill(0),extraSum=0;
  A(extra<0||m===2,"outside-menu requires full decode");
  if(policy!=="compact"){acquire(i+":0");if(m===2)acquire(i+":1")}
  for(let j=0;j<TILE;j++){
   let x=0,v=-1;
   if(policy==="compact"){
    A(m===2,"compact full only");let first=Math.floor((i*TILE+j)*7/(8*P)),last=Math.floor(((i*TILE+j)*7+6)/(8*P));acquire("c:"+first);if(last!==first)acquire("c:"+last);v=r.s.get(i*TILE+j)
   }else{x=r.tiles[i][0].get(j);if(m===2)v=decode(x,r.tiles[i][1].get(j),mode)}
   for(let q=0;q<Q;q++){let b;if(m===2){let z=dot(v,q,j%PAT);exactDotTerms+=8;b=[z,z]}else b=support(mode,q,j%PAT,x);lo[q]+=b[0];hi[q]+=b[1];compileOps+=2}
   if(extra>=0){extraSum+=dot(v,extra,j%PAT);exactDotTerms+=8}
  }
  s.tiles[i]={mode:m,lo,hi};if(m===2)exactCompiles++;else prefixCompiles++;return extraSum;
 }
 function bounds(q){let l=0,h=0;for(let i=0;i<NT;i++){let a=s.tiles[i],b=a.mode?[a.lo[q],a.hi[q]]:base[q];l+=b[0];h+=b[1];queryOps+=2}return [l,h]}
 function raw(q){let z=0;for(let i=0;i<N;i++){z+=dot(r.s.get(i),q,i%PAT);rawTerms++}return z}
 function delta(i,old,v,known){
  let tile=Math.floor(i/TILE),a=s.tiles[tile],p=i%PAT;
  if(!known){s.tiles[tile]={mode:0,lo:Array(Q).fill(0),hi:Array(Q).fill(0)};invalidations++;return}
  if(!a.mode)return;
  for(let q=0;q<Q;q++){let b,c;if(a.mode===2){let x=dot(old,q,p),y=dot(v,q,p);exactDotTerms+=16;b=[x,x];c=[y,y]}else{b=support(mode,q,p,code(old,mode)[0]);c=support(mode,q,p,code(v,mode)[0])}a.lo[q]+=c[0]-b[0];a.hi[q]+=c[1]-b[1];writerOps+=4}
 }
 const usesTable=policy==="xor"||policy==="raw";if(usesTable)tableRebuilds++;
 let q=0;
 for(let t=0;t<T;t++){
  stagePages=0;scratch.clear();
  if(t>0&&t%3===0){let i=rnd(N),old=r.s.get(i),v=old^(1<<rnd(7)),known=t!==12;epoch++;r.put(i,v);s.epoch=epoch;writerTouches+=policy==="compact"||policy==="sweep"?1+Number(Math.floor(i*7/(8*P))!==Math.floor((i*7+6)/(8*P))):2;receiptBytes+=known?24:16;delta(i,old,v,known)}
  if(t===9&&policy!=="sweep"){let b=snapshot(s);writes++;reads++;s=restore(b.slice(),epoch,contract);A(s,"restore");stale+=+(restore(b,epoch+1,contract)===null);crossContractRejected+=+(restore(b,epoch,contract^1)===null);let bad=b.slice();bad[bad.length-1]^=1;A(restore(bad,epoch,contract)===null,"tamper");if(usesTable)tableRebuilds++}
  // Shared public demand schedule; next query depends on actual result.
  // Off-menu demand at stage15 forces exact native sweep, no guessed suffix.
  const off=t===15;if(off)q=Q;
  let threshold=kind==="paired_cancellation"||kind==="mixed_menu"?(q===0||q===1||q===4?5000:0):0;
  let got,method;
  if(policy==="sweep"){
   reads+=4;stagePages+=4;got=raw(q)>=threshold;method="native";
  }else if(off){
   // The fallback reads the actual candidate backing, not the oracle copy.
   // Fuse compilation of all menu rows into this paid full scan.
   let z=0;for(let i=0;i<NT;i++)z+=load(i,2,q);got=z>=threshold;method="fallback+compile";
  }else if(policy==="full"||policy==="compact"){
   for(let i=0;i<NT;i++)if(s.tiles[i].mode!==2)load(i,2);
   let [l,h]=bounds(q);A(l===h,"exact");got=l>=threshold;method="full"
  }else{
   let [l,h]=bounds(q);
   const resolved=()=>l>=threshold||h<threshold;
   // Acquire one stream at a time; choose by worst unresolved width and
   // page price. No hidden realized values used for order.
   while(!resolved()){
    let cand=[];for(let i=0;i<NT;i++){let a=s.tiles[i];if(a.mode<2){let b=a.mode?[a.lo[q],a.hi[q]]:base[q],cost=a.mode===0?1:1+Number(!scratch.has(i+":0"));cand.push({i,m:a.mode+1,ratio:(b[1]-b[0])/cost})}}
    cand.sort((a,b)=>b.ratio-a.ratio||a.i-b.i);A(cand.length,"unresolved exact");load(cand[0].i,cand[0].m);[l,h]=bounds(q)
   }
   got=l>=threshold;method=s.tiles.every(a=>a.mode===2)?"exact":"interval";certified+=+(method==="interval")
  }
  let exact=raw(q);A(got===(exact>=threshold),"exact decision");
  if(q<Q&&policy!=="sweep"){let [l,h]=bounds(q);A(l<=exact&&exact<=h,"bound validity");if(l===h)A(l===exact,"exact sum")}
  trace.push({t,q,got,method,modes:s.tiles.map(x=>x.mode),stagePages});checks++;
  if(kind==="paired_cancellation")q=got?0:1;else if(kind==="mixed_menu")q=t%4===0?(got?2:3):(got?0:4);else q=(q+1+Number(got)*2)%Q;
 }
 cases.push({kind,policy,reads,writes,totalPages:reads+writes,certified,prefixCompiles,exactCompiles,invalidations,compileOps,writerOps,queryOps,writerTouches,receiptBytes,rawTermsVerification:rawTerms,checks,stale,stateBytes:policy==="sweep"?0:snapshot(s).length,publicSupportBytes:usesTable?packedSupport[mode].byteLength:0,publicCoarseBytes:usesTable?Q*2*8:0,modeledResidentBytes:policy==="sweep"?0:snapshot(s).length+(usesTable?packedSupport[mode].byteLength+Q*2*8:0),tableRebuilds,tableBuildSignTerms:tableRebuilds*Q*PAT*128*8,exactDotTerms,crossContractRejected,rawLogicalBytes:r.s.data.length,splitLogicalBytes:r.tiles.reduce((n,a)=>n+a[0].data.length+a[1].data.length,0),rawStoredPages:4,splitStoredPages:4,logicalScratchLimit:2*P+(policy==="sweep"?0:snapshot(s).length+(usesTable?packedSupport[mode].byteLength+Q*2*8:0)),peakScratchPages,evictedScratch,trace})
}
return {scope:"Synthetic 7-bit seeds with even-parity 8-lane extension; exact signed integer threshold, adaptive menu and versioned aggregate certificate. Packed compact raw and split 3+4 streams; two scratch page buffers LRU; raw exact derived compilers (compact and split) and raw coordinate-prefix competitor. Fallback reads candidate backing, simultaneously compiles menu. No native IQ2 magnitude/scale/FMA, no actual H2D/NVMe/latency. Writer receipts modeled; checkpoint checksum not authentication. Public support table serialized int16 and budgeted with state; coefficients generated from public formula, code and runtime overhead excluded; explicit table construction and exact dot term counts.",supportChecks,roundtrips:256,cases}
}
console.log(JSON.stringify(lazySignCompiler(),null,2));
