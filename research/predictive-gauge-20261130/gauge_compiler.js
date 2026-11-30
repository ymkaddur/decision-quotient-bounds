/* Predictive gauge quotient: joint robust/expected state minimization. */
function gaugeCompiler(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},B=2;
let seed=0x9fe5a12b;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const K=2,P=12,n=P*K,H=3,Q=2,R=3;
const idx=(v,f,r)=>v*6+f*3+r,dec=p=>[Math.floor(p/6),Math.floor(p%6/3),p%3];
function model(i){
 const p0=Array.from({length:H+1},()=>Array.from({length:n},()=>rnd(5)-2));
 const terminal=Array.from({length:P},()=>rnd(4)),T=Array.from({length:H},(_,t)=>Array.from({length:Q},(_,q)=>Array.from({length:R},(_,a)=>Array.from({length:P},(_,p)=>{
  let [v,f,r]=dec(p),out=q?v&f:v^f;
  // Version-valid certificate, paid acquisition, always legal exact fallback.
  let legal=a===2&&(i%5!==0||!f&&r===0||r>=1)||a===0&&f===1||a===1&&r>=1;
  let edges=Array.from({length:B},(_,z)=>{
   let newV=v^(rnd(4)===0?1:0),fresh=a===0?f:1,newR=r-(a===1?1:0);
   if(rnd(3)===0)fresh=0; // mutation or expiry invalidates certificate
   if(newR<0)newR=0;
   return {y:idx(newV,fresh,newR),o:a===0?rnd(2):out,c:6+a*2+rnd(3)}
  });
  return {legal,out,edges}
 }))));
 let trans=T.map((stage,t)=>stage.map(rows=>rows.map(acts=>Array.from({length:n},(_,x)=>{
  let z=acts[Math.floor(x/K)];return {legal:z.legal,out:z.out,edges:z.edges.map(e=>{let y=e.y*K+rnd(K);return {y,o:e.o,c:e.c+p0[t][x]-p0[t+1][y]+(i%3===0?0:rnd(i%3===1?2:5))}})}
 }))));
 let term=Array.from({length:n},(_,x)=>terminal[Math.floor(x/K)]+p0[H][x]);
 let init=Array.from({length:n},()=>0);for(let z=0;z<4;z++)init[rnd(n)]+=1+rnd(3);
 const accept=Array.from({length:n},(_,x)=>i%7!==0||dec(Math.floor(x/K))[1]===1);return {trans,term,accept,init,n,H,Q,R};
}
// Partition by backwards signatures; support and probability always exact.
// Mode exact joint max/mean; mode approximate ignore normalized costs but use
// upper per-group max and sum. phi derived from first legal group's max.
function quotient(M,mode){
 const P=[],phi=[],table=[],counts=[],errorW=[],errorE=[];
 const group=(t,q,a,x)=>{
  const z=M.trans[t][q][a][x];if(!z.legal)return null;
  let G=new Map();for(let e of z.edges){let j=P[t+1][e.y],k=[e.o,z.out,j].join(","),c=e.c+phi[t+1][e.y],g=G.get(k)??{o:e.o,out:z.out,j,w:0,max:-Infinity,sum:0};g.w++;g.max=Math.max(g.max,c);g.sum+=c;G.set(k,g)}
  return [...G.values()].sort((a,b)=>a.o-b.o||a.out-b.out||a.j-b.j);
 };
 const terminalClasses=new Map(),terminalAllowed=[];P[M.H]=M.accept.map(v=>{if(!terminalClasses.has(v)){terminalClasses.set(v,terminalClasses.size);terminalAllowed.push(v)}return terminalClasses.get(v)});phi[M.H]=M.term.slice();counts[M.H]=terminalClasses.size;
 for(let t=M.H-1;t>=0;t--){
  const classes=new Map(),rows=[];
  P[t]=[];phi[t]=[];table[t]=[];
  for(let x=0;x<M.n;x++){
   const row=Array.from({length:M.Q},(_,q)=>Array.from({length:M.R},(_,a)=>group(t,q,a,x)));
   const anchor=mode==="ordinary"?0:row.flat().find(z=>z!==null)[0].max;
   phi[t][x]=anchor;
   for(let G of row.flat())if(G!==null)for(let g of G){g.max-=anchor;g.sum-=g.w*anchor}
   const sig=JSON.stringify(row.map(A=>A.map(G=>G===null?null:G.map(g=>mode==="approx"?[g.o,g.out,g.j,g.w]:[g.o,g.out,g.j,g.w,g.max,g.sum]))));
   let j=classes.get(sig);if(j===undefined){j=classes.size;classes.set(sig,j);rows.push([])}P[t][x]=j;rows[j].push(row)
  }
  counts[t]=rows.length;let ew=0,ee=0;
  for(let rr of rows){
   let row=rr[0].map((acts,q)=>acts.map((G,a)=>G===null?null:G.map((g,k)=>{
    let V=rr.map(row=>row[q][a][k]);A(V.every(v=>v.o===g.o&&v.out===g.out&&v.j===g.j&&v.w===g.w),"joint support");
    let max=Math.max(...V.map(v=>v.max)),sum=Math.max(...V.map(v=>v.sum));
    ew=Math.max(ew,max-Math.min(...V.map(v=>v.max)));return {...g,max,sum,spread:sum-Math.min(...V.map(v=>v.sum))}
   })));
   for(let G of row.flat())if(G)ee=Math.max(ee,G.reduce((s,g)=>s+g.spread,0)/B);
   table[t].push(row)
  }
  errorW[t]=ew;errorE[t]=ee;if(mode!=="approx")A(ew===0&&ee===0,"exact signature");
 }
 return {P,phi,table,counts,errorW,errorE,terminalAllowed};
}
function solve(M,kind,Q0=null){
 const expected=kind==="expected",memo=new Map();let calls=0,expanded=0,peak=0,hits=0;
 function reduce(P){if(!Q0)return P;let D=new Map();for(let p of P){let z=D.get(p.x);if(!z)D.set(p.x,{...p});else {z.h=Math.max(z.h,p.h);z.m+=p.m}}return [...D.values()].sort((a,b)=>a.x-b.x)}
 function V(t,q,S){
  calls++;S=reduce(S);peak=Math.max(peak,S.length);
  if(t===M.H){if(S.some(p=>!(Q0?Q0.terminalAllowed[p.x]:M.accept[p.x])))return {value:Infinity,policy:null};return {value:expected?S.reduce((a,p)=>a+p.m*(Q0?0:M.term[p.x]),0):Math.max(...S.map(p=>p.h+(Q0?0:M.term[p.x]))),policy:{done:true}}}
  const k=[t,q,...S.map(p=>[p.x,expected?p.m:p.h].join(","))].join(";");
  if(Q0&&memo.has(k)){hits++;return memo.get(k)}expanded++;
  let best=Infinity,policy=null;
  for(let a=0;a<M.R;a++){
   let groups=new Map(),ok=true,immediate=0;
   function offer(p,e){
    let g=groups.get(e.o);if(!g){g={out:e.out,P:[]};groups.set(e.o,g)}if(g.out!==e.out)return false;
    g.P.push({x:e.j,h:p.h+e.max,m:p.m*e.w});immediate+=p.m*e.sum*B**(M.H-t-1);return true
   }
   outer:for(let p of S){
    let G;
    if(Q0)G=Q0.table[t][p.x][q][a];
    else {let z=M.trans[t][q][a][p.x];G=z.legal?z.edges.map(e=>({o:e.o,out:z.out,j:e.y,max:e.c,sum:e.c,w:1})):null}
    if(G===null){ok=false;break}
    for(let e of G)if(!offer(p,e)){ok=false;break outer}
   }
   if(!ok)continue;let v=expected?immediate:-Infinity,ch={};
   for(let [o,g] of groups){let r=V(t+1,g.out,g.P);if(!r.policy){ok=false;break}v=expected?v+r.value:Math.max(v,r.value);ch[o]={out:g.out,p:r.policy}}
   if(ok&&v<best){best=v;policy={a,ch}}
  }
  let r={value:best,policy};if(Q0)memo.set(k,r);return r
 }
 const P=M.init.flatMap((m,x)=>m?[{x:Q0?Q0.P[0][x]:x,h:Q0?Q0.phi[0][x]:0,m}]:[]);
 let result=V(0,0,P),offset=expected&&Q0?M.init.reduce((s,m,x)=>s+m*Q0.phi[0][x],0)*B**M.H:0;
 // Independent direct replay with all actual worlds and edge outcomes.
 function replay(t,q,P,policy){
  if(t===M.H){A(P.every(p=>M.accept[p.x]),"terminal obligation");return {w:Math.max(...P.map(p=>p.h+M.term[p.x])),e:P.reduce((s,p)=>s+p.m*(p.h+M.term[p.x]),0)}}
  const G=new Map();
  for(let p of P){let tr=M.trans[t][q][policy.a][p.x];A(tr.legal,"replay legality");
   for(let e of tr.edges){let b=policy.ch[e.o];A(b&&b.out===tr.out,"replay exact");if(!G.has(e.o))G.set(e.o,[]);G.get(e.o).push({x:e.y,h:p.h+e.c,m:p.m})}}
  let w=-Infinity,e=0;for(let [o,S] of G){let b=policy.ch[o],r=replay(t+1,b.out,S,b.p);w=Math.max(w,r.w);e+=r.e}return {w,e}
 }
 let check=result.policy?replay(0,0,M.init.flatMap((m,x)=>m?[{x,h:0,m}]:[]),result.policy):null;
 return {value:Number.isFinite(result.value)?result.value+offset:null,calls,expanded,peak,hits,check,policy:result.policy}
}
let cases=0,feasible=0,exactGaugeReduced=0,approxRegretW=0,approxRegretE=0,counts={full:0,plain:0,gauge:0,approx:0},work={},maxBoundW=0,maxRegretW=0,maxRegretE=0,largeWitness=null;
for(let i=0;i<120;i++){
 let M=model(i),p=quotient(M,"ordinary"),g=quotient(M,"exact"),a=quotient(M,"approx");
 let F=solve(M,"worst"),E=solve(M,"expected"),G=solve(M,"worst",g),EG=solve(M,"expected",g),U=solve(M,"worst",a),EU=solve(M,"expected",a),O=solve(M,"worst",p);
 A(F.value===G.value&&F.value===O.value&&E.value===EG.value,"exact joint quotient");
 A((F.value===null)===(U.value===null)&&(E.value===null)===(EU.value===null),"exact legality");
 const den=M.init.reduce((s,x)=>s+x,0)*B**M.H,ew=a.errorW.reduce((s,x)=>s+x,0),ee=a.errorE.reduce((s,x)=>s+x,0);
 if(F.value!==null){
  feasible++;A(G.check.w===F.value&&EG.check.e===E.value,"exact replay");
  A(U.value>=F.value&&U.value<=F.value+ew&&U.check.w<=U.value&&U.check.w>=F.value,"robust bound");
  A(EU.value>=E.value&&EU.value<=E.value+ee*den&&EU.check.e<=EU.value&&EU.check.e>=E.value,"expected bound");
  let rw=U.check.w-F.value,re=(EU.check.e-E.value)/den;approxRegretW+=+(rw>0);approxRegretE+=+(re>0);maxRegretW=Math.max(maxRegretW,rw);maxRegretE=Math.max(maxRegretE,re);maxBoundW=Math.max(maxBoundW,ew)
 }
 let c=p.counts.slice(0,H).reduce((s,x)=>s+x,0),d=g.counts.slice(0,H).reduce((s,x)=>s+x,0),e=a.counts.slice(0,H).reduce((s,x)=>s+x,0);
 A(d<=c,"gauge coarsens plain");exactGaugeReduced+=+(d<c);counts.full+=n*H;counts.plain+=c;counts.gauge+=d;counts.approx+=e;
 for(let [k,r] of Object.entries({full:F,fullE:E,plain:O,gauge:G,gaugeE:EG,approx:U,approxE:EU})){if(!work[k])work[k]={expanded:0,calls:0,peak:0,hits:0};for(let k0 of ["expanded","calls","hits"])work[k][k0]+=r[k0];work[k].peak=Math.max(work[k].peak,r.peak)}
 if(!largeWitness&&F.value!==null&&g.counts[0]<p.counts[0])largeWitness={case:i,counts:{plain:p.counts,gauge:g.counts,approx:a.counts},values:[F.value,E.value,U.value,EU.value],bounds:[ew,ee],den};
 cases++
}
// Same support/max but different probability masses can change expectation;
// same mass/mean but different max changes robust optimum.
const examples={meanNotMax:{a:[0,2],b:[1,1],mean:1,worst:[2,1]},maxNotMean:{a:[0,2],b:[2,2],max:2,mean:[1,2]},guard:{valid:"same scalar cost, expired vs live certificate differ in legal actions"},gauge:{prefix:3,refund:2,terminalCorrectionRequired:true}};
return {scope:"Finite-horizon joint robust/expected gauge bisimulation on augmented hidden states with version-validity guards, resource consumption, expiry, terminal obligations, adaptive nonlinear Boolean requests; some fallback guards disable exact fallback. Exact joint observation/output/successor block probabilities and normalized worst/weighted mean costs; approximate grouping only drops cost equality and uses upper envelopes. Full path reference and direct replay, no real measurements.",cases,feasible,exactGaugeReduced,counts,work,approxRegretW,approxRegretE,maxRegretW,maxRegretE,maxBoundW,largeWitness,examples}
}
console.log(JSON.stringify(gaugeCompiler(),null,2));
