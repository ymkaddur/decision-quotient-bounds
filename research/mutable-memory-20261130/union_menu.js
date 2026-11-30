/* Strong persistent union-menu baseline. */
function unionMenu(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},B=x=>BigInt(x),P=4096,d=5,G=64,D=16,N=16384,per=256,dim=D+1,pop=x=>{let n=0;for(;x;x&=x-1)n++;return n};
let seed=0x218d8b15;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const key=id=>Math.floor(id/per),weight=(q,k)=>1n<<B(pop(k&q.p)+pop(q.n)-pop(k&q.n)),active=(q,k)=>q.mask>>(k>>d)&1;
const q0={mask:3,p:3,n:0},wide={mask:3,p:7,n:0},zero=()=>Array(dim).fill(0n);
function add(a,b,m=1n){for(let j=0;j<dim;j++)a[j]+=m*b[j]}
const fields=[0,1,2,4,8,16];
function bank(){const cols=Array.from({length:D},()=>new Uint8Array(N/2)),alive=new Uint8Array(N);alive.fill(1);
 const r={cols,alive,get(i,j){return (this.cols[j][i>>1]>>(4*(i&1))&15)-8},set(i,j,v){let a=4*(i&1);this.cols[j][i>>1]=(this.cols[j][i>>1]&~(15<<a))|((v+8)<<a)}};
 for(let i=0;i<N;i++)for(let j=0;j<D;j++)r.set(i,j,rnd(16)-8);return r}
function row(r,i){return [B(r.alive[i]),...Array.from({length:D},(_,j)=>B(r.alive[i]*r.get(i,j)))]}
function makeState(){return Array.from({length:13},zero)}
function update(s,k,v){let g=k>>d,ops=0;for(let j=0;j<6;j++)if((k&fields[j])===fields[j]){add(s[g*6+j],v);ops+=dim}add(s[12],v,weight(wide,k));return ops+2*dim}
function raw(r,q){let z=zero();for(let i=0;i<N;i++)if(r.alive[i]&&active(q,key(i)))add(z,row(r,i),weight(q,key(i)));return z}
function query(s,q){if(q.mask===3&&q.p===7&&q.n===0)return s[12].slice();
 A(pop(q.p|q.n)<=1,"unknown reader");let j=q.p|q.n?1+31-Math.clz32(q.p|q.n):0,z=zero();
 for(let g=0;g<2;g++)if(q.mask>>g&1){if(!j)add(z,s[g*6]);else{add(z,s[g*6],q.n?2n:1n);add(z,s[g*6+j],q.n?-1n:1n)}}return z}
function serialize(s,epoch){let a=new Uint8Array(24+s.length*dim*8),v=new DataView(a.buffer);v.setUint32(0,0x4d31554e,true);v.setUint32(4,epoch,true);v.setUint32(8,s.length,true);let i=24;for(let r of s)for(let x of r){A(x>=-(1n<<63n)&&x<(1n<<63n),"overflow");v.setBigInt64(i,x,true);i+=8}return a}
function restore(a,epoch){let v=new DataView(a.buffer,a.byteOffset,a.byteLength);if(v.getUint32(0,true)!==0x4d31554e||v.getUint32(4,true)!==epoch||v.getUint32(8,true)!==13||a.length!==24+13*dim*8)return null;let s=makeState(),i=24;for(let r of s)for(let j=0;j<dim;j++){r[j]=v.getBigInt64(i,true);i+=8}return s}
function route(z){const t=Array.from({length:D},(_,i)=>i).sort((a,b)=>z[a+1]>z[b+1]?-1:z[a+1]<z[b+1]?1:a-b).slice(0,2);return {mask:z[1]>=0n?1:2,idx:(t[0]+2*t[1])%d,neg:z[t[0]+1]<0n,t}}
const results=[];
for(const pattern of ["stable_then_one_expansion","frequent_expansion"]){
 seed=0x218d8b15;let r=bank(),s=makeState(),initial=zero(),buildOps=0,updateOps=0,epoch=0,trace=[];
 for(let i=0;i<N;i++){const k=key(i),v=row(r,i);buildOps+=update(s,k,v);add(initial,v,weight(q0,k));buildOps+=2*dim}
 let q=q0,checkpointBytes=0,writerTouches=0,receiptBytes=0;
 for(let t=0;t<12;t++){
  if(t>0){const id=rnd(N),k=key(id),v=row(r,id),was=r.alive[id],now=t%4===0?0:1,newv=Array.from({length:D},()=>rnd(16)-8);
   updateOps+=update(s,k,[B(now)-v[0],...newv.map((z,j)=>B(now*z)-v[j+1])]);writerTouches+=D+Number(was!==now);receiptBytes+=16+D;r.alive[id]=now;for(let j=0;j<D;j++)r.set(id,j,newv[j]);epoch++}
  if(t===6){let a=serialize(s,epoch);checkpointBytes=a.length;s=null;s=restore(a.slice(),epoch);A(s&&!restore(a,epoch+1),"version")}
  if(pattern==="frequent_expansion"&&t>0||pattern==="stable_then_one_expansion"&&t===9)q=wide;
  const z=t===0?initial:query(s,q),v=raw(r,q);A(z.every((x,j)=>x===v[j]),"same exact output");
  const p=route(z),bit=1<<p.idx;trace.push({t,mask:p.mask,top:p.t});q={mask:p.mask,p:p.neg?0:bit,n:p.neg?bit:0}
 }
 results.push({pattern,residentBytes:24+13*dim*8,transientBytes:24+14*dim*8,readPages:35,writePages:1,totalPages:36,checkpointBytes,writerTouches,receiptBytes,buildOps,updateOps,trace})
}
return {scope:"Strong retained union of declared possible readers, same seeded packed int4 bank/writer sequence as menu comparator, exact dyadic outputs and mutable versioned snapshot. Future menu known, actual query path adaptive; no hidden future values. One 4KiB resident payload; common metadata/writer cost separate, modeled pages only.",results};
}
console.log(JSON.stringify(unionMenu(),null,2));
