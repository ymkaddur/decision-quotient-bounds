/* Versioned packed parity transport with exact finite-fiber policy. */
function packedTransport(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},PAGE=4096,N=PAGE*8,H=12,ALL=255;
function parity(x){x^=x>>>16;x^=x>>>8;x^=x>>>4;return 0x6996>>(x&15)&1}
const worlds=U=>Array.from({length:8},(_,x)=>x).filter(x=>U>>x&1);
const mask=X=>X.reduce((s,x)=>s|1<<x,0);
function fiber(r,v){return mask(Array.from({length:8},(_,x)=>x).filter(x=>parity(x&r)===v))}
function known(U,r){let X=worlds(U),v=parity(X[0]&r);return X.every(x=>parity(x&r)===v)?v:-1}
const f=(q,x)=>q===0?parity(x&3):q===1?((x&1)&((x>>2)&1)):q===2?Number(!!(x&3)):parity(x&6);
const next=(q,v)=>(q+1+2*v)%4;
function groups(U,ob){let g=new Map();for(let x of worlds(U)){let k=ob(x);g.set(k,(g.get(k)||0)|1<<x)}return g}
function observation(x,r){return x&r}
function writer(U,t,mode,layout){
 let m=t===7?"none":mode,need=m==="generated"&&known(U,2)<0,price=need?(layout==="columns"?1:3):0,G=new Map();
 for(let x of worlds(U))for(let u=0;u<2;u++){
  let y=x^u,o=m==="none"?0:m==="delta"?u:u^((x>>1)&1);
  if(need)o|=(layout==="columns"?(y&2):(y&7))<<1;
  G.set(o,(G.get(o)||0)|1<<y)
 }
 return {m,need,price,G}
}
function compile(layout,mode,policy){
 const actions=layout==="columns"?[1,2,4]:[7],price=layout==="columns"?1:3,M=new Map();let calls=0,expanded=0,term=0;
 function V(t,q,U){
  calls++;let k=[t,q,U].join(":");if(M.has(k))return M.get(k);expanded++;
  let X=worlds(U),v=f(q,X[0]),sure=X.every(x=>f(q,x)===v),best=Infinity,act=null;
  if(sure){
   for(let r=0;r<8;r++){
    if(policy==="coordinate"&&![0,1,2,4].includes(r))continue;
    let z=known(U,r);if(z<0)continue;
    let val=0;
    if(t+1<H){
     let W=writer(fiber(r,z),t+1,mode,layout),b=0;
     for(let U1 of W.G.values())b=Math.max(b,V(t+1,next(q,v),U1).value);
     val=W.price+b
    }
    if(val<best){best=val;act={commit:true,r,z,v}}
   }
   term++
  }
  if(!(sure&&policy==="first"))for(let r of actions){
   let G=groups(U,x=>observation(x,r));if(G.size<2)continue;
   let b=price+Math.max(...[...G.values()].map(U1=>V(t,q,U1).value));
   if(b<best){best=b;act={read:r}}
  }
  A(act&&Number.isFinite(best),"finite raw fallback");let z={value:best,act};M.set(k,z);return z
 }
 return {V,initial:V(0,0,ALL).value,stats:()=>({calls,expanded,term})}
}
const bitpar=Array.from({length:256},(_,i)=>parity(i));
class Bank{
 constructor(layout,seed){
  this.layout=layout;this.buf=new Uint8Array(3*PAGE);
  let s=seed>>>0;for(let i=0;i<N;i++)for(let d=0;d<3;d++){
   s^=s<<13;s^=s>>>17;s^=s<<5;this.set(i,d,s&1)
  }
 }
 address(i,d){let k=this.layout==="columns"?d*N+i:3*i+d;return [k>>3,k&7]}
 get(i,d){let [j,b]=this.address(i,d);return this.buf[j]>>b&1}
 set(i,d,v){let [j,b]=this.address(i,d);this.buf[j]=(this.buf[j]&~(1<<b))|(v<<b)}
 read(r){
  let x=0;
  if(this.layout==="columns"){
   for(let d=0;d<3;d++)if(r>>d&1){let z=0;for(let i=d*PAGE;i<(d+1)*PAGE;i++)z^=bitpar[this.buf[i]];x|=z<<d}
  }else{
   A(r===7,"compact full global-parity scan");
   for(let j=0;j<this.buf.length;j++){
    let b=this.buf[j],phase=(j*8)%3;for(let k=0;k<8;k++)if(b>>k&1)x^=1<<((phase+k)%3)
   }
  }return x
 }
 reference(){let x=0;for(let i=0;i<N;i++)for(let d=0;d<3;d++)if(this.get(i,d))x^=1<<d;return x}
}
function snap(r,z,epoch,contract){
 let b=new Uint8Array(24),v=new DataView(b.buffer);v.setUint32(0,0x4d315650,true);v.setUint32(4,epoch,true);v.setUint32(8,contract,true);v.setUint32(12,r,true);v.setUint32(16,z,true);
 let h=2166136261>>>0;for(let i=0;i<20;i++)h=Math.imul(h^b[i],16777619)>>>0;v.setUint32(20,h,true);return b
}
function restore(b,epoch,contract){
 if(b.length!==24)return null;let v=new DataView(b.buffer,b.byteOffset,b.byteLength);if(v.getUint32(0,true)!==0x4d315650||v.getUint32(4,true)!==epoch||v.getUint32(8,true)!==contract)return null;
 let h=2166136261>>>0;for(let i=0;i<20;i++)h=Math.imul(h^b[i],16777619)>>>0;if(h!==v.getUint32(20,true))return null;
 let r=v.getUint32(12,true),z=v.getUint32(16,true);return r<8&&z<2&&(r||!z)?{r,z}:null
}
function run(bank,layout,mode,policy,C){
 let raw=new Bank(layout,bank===0?0x9fe5a12b:0x5ca78b13),s=0x6ab23c91,q=0,U=ALL,ret={r:0,z:0},epoch=0,contract=(layout==="columns"?1:2)+8*["none","external","generated","delta"].indexOf(mode),cp=null;
 let queryPages=0,producerPages=0,writerTouches=0,cpWrites=0,cpReads=0,receiptBytes=0,staleRejected=0,corruptRejected=0,offMenu=0,voluntary=0,checks=0,trace=[];
 for(let t=0;t<H;t++){
  let w=0,touched=new Set();
  if(t>0){
   if(t===5||t===10){A(cp,"checkpoint");ret=null;let v=restore(cp,epoch,contract);A(v,"restore exact");ret=v;cpReads++;staleRejected+=+(restore(cp,epoch+1,contract)===null);let bad=cp.slice();bad[15]^=1;corruptRejected+=+(restore(bad,epoch,contract)===null)}
   U=fiber(ret.r,ret.z);
   // The environment knows actual flipped positions; the consumer does not.
   let k=bank===0?1+(t%3===0?1:0):1+(t%2);for(let j=0;j<k;j++){s^=s<<13;s^=s>>>17;s^=s<<5;let i=(s>>>0)%N;raw.set(i,0,raw.get(i,0)^1);touched.add(raw.address(i,0)[0]>>12);w^=1}
   writerTouches+=touched.size;epoch++;
   const W=writer(U,t,mode,layout);let b=known(U,2),o=0;
   // External receipt is an explicit assumed information channel. Its
   // construction is not charged in that arm; generated arm pays it.
   if(W.m==="delta"){o=w;receiptBytes+=12}
   else if(W.m==="external"||W.m==="generated"){
    if(W.need){let y=raw.read(layout==="columns"?2:7);b=(y>>1)&1;o|=(layout==="columns"?y&2:y&7)<<1;producerPages+=W.price}
    else if(b<0){A(W.m==="external","generation visibility");b=(raw.reference()>>1)&1}
    o|=w^b;receiptBytes+=12
   }
   U=W.G.get(o);A(U,"causal writer branch")
  }
  let x=raw.reference();A(U>>x&1,"actual world retained");
  let reads=0,hadCertificate=false;
  while(true){
   let z=C.V(t,q,U).act;if(z.commit){A(z.v===f(q,x),"functional exact");checks++;
    ret={r:z.r,z:z.z};A(parity(x&ret.r)===ret.z,"retention");
    trace.push({t,q,out:z.v,retained:ret.r,readPages:reads,possible:worlds(U).length,epoch});
    q=next(q,z.v);break
   }
   if(worlds(U).every(y=>f(q,y)===f(q,x)))hadCertificate=true;
   let v=raw.read(z.read);reads+=layout==="columns"?1:3;U=groups(U,y=>y&z.read).get(v);A(U&&U>>x&1,"acquisition branch")
  }
  voluntary+=+hadCertificate;queryPages+=reads;
  if(t===4||t===9){cp=snap(ret.r,ret.z,epoch,contract);cpWrites++;A(restore(cp,epoch,contract),"snapshot")}
 }
 A(queryPages+producerPages<=C.initial,"robust cost bound");
 return {bank,layout,mode,policy,queryPages,producerPages,totalPages:queryPages+producerPages+cpWrites+cpReads,writerTouches,cpWrites,cpReads,receiptBytes,staleRejected,corruptRejected,voluntary,checks,robustReadBound:C.initial,residentPayloadB:24,checkpointB:24,rawLogicalB:3*PAGE,scratchPageBuffers:1,trace}
}
let cases=[],compilers=[],checks=0,strict=0,firstGap=0,modeledWins=0;
for(let layout of ["columns","compact"])for(let mode of ["none","external","generated","delta"]){
 let Q={};for(let policy of ["coordinate","functional","first"]){let C=compile(layout,mode,policy);Q[policy]=C;compilers.push({layout,mode,policy,worstRead:C.initial,...C.stats()});for(let bank=0;bank<2;bank++){let r=run(bank,layout,mode,policy,C);cases.push(r);checks+=r.checks}}
 A(Q.functional.initial<=Q.coordinate.initial&&Q.functional.initial<=Q.first.initial,"policy dominance");strict+=+(Q.functional.initial<Q.coordinate.initial);firstGap+=+(Q.functional.initial<Q.first.initial)
}
for(let bank=0;bank<2;bank++){let a=cases.filter(x=>x.bank===bank),ref=JSON.stringify(a[0].trace.map(t=>[t.q,t.out]));A(a.every(x=>JSON.stringify(x.trace.map(t=>[t.q,t.out]))===ref),"same adaptive demands")}
for(let layout of ["columns","compact"])for(let bank=0;bank<2;bank++){let a=cases.find(x=>x.bank===bank&&x.layout===layout&&x.mode==="external"&&x.policy==="functional"),b=cases.find(x=>x.bank===bank&&x.layout===layout&&x.mode==="none"&&x.policy==="functional");modeledWins+=+(a.totalPages<b.totalPages)}
return {scope:"Actual packed GF2 parity streams, three 4KiB pages in both layouts, one retained linear action and versioned checkpoint. Exact DP for the declared full-fiber forgetting model: adaptive nonlinear consumers, voluntary reads, adversarial writer bit and observed feedback. Deliberate forgetting at boundary may overapproximate physical histories; optimal within this abstract contract, not all controllers. Independent raw bit-level replay. External feedback is explicitly assumed; generated feedback charges actual parity-page scan; delta is strong writer interface. Synthetic pages/touches, no native IQ/FP/H2D/latency claim.",cases:cases.length,checks,strict,firstGap,modeledWins,compilers,arms:cases}
}
console.log(JSON.stringify(packedTransport(),null,2));
