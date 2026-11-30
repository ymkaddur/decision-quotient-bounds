/* Exact closed covers vs partitions for cyclic functional memory. */
function closedCovers(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},ix=(s,n)=>Array.from({length:n},(_,i)=>i).filter(i=>s>>i&1),pop=s=>ix(s,32).length;
let seed=0x94b72c31;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function make(n,e){return {n,e,obs:Array.from({length:e},()=>Array.from({length:n},()=>rnd(2))),out:Array.from({length:e},()=>Array.from({length:n},()=>rnd(2))),next:Array.from({length:e},()=>Array.from({length:n},()=>rnd(n)))}}
function successor(M,S){
 let obligations=[];
 for(let a=0;a<M.e;a++){
  let m=new Map();for(let x of ix(S,M.n)){let o=M.obs[a][x],f=M.out[a][x],y=M.next[a][x];
   if(m.has(o)&&m.get(o).f!==f)return null;
   if(!m.has(o))m.set(o,{a,o,f,image:0});
   m.get(o).image|=1<<y;
  }obligations.push(...m.values())
 }return obligations;
}
function solve(M,disjoint=false){
 const all=(1<<M.n)-1,opts=[];
 for(let S=1;S<=all;S++){let R=successor(M,S);if(R)opts.push({S,R})}
 let checks=0;
 for(let k=1;k<=M.n;k++){
  let chosen=[];
  function go(i,cover){
   if(chosen.length===k){
    checks++;if(cover!==all)return null;
    if(!chosen.every(c=>c.R.every(o=>chosen.some(v=>(v.S&o.image)===o.image))))return null;
    return chosen.map(c=>({S:c.S,R:c.R.map(o=>({...o,to:chosen.findIndex(v=>(v.S&o.image)===o.image)}))}));
   }
   for(let j=i;j<opts.length;j++){let v=opts[j];if(disjoint&&(cover&v.S))continue;chosen.push(v);let r=go(j+1,cover|v.S);if(r)return r;chosen.pop()}return null
  }let r=go(0,0);if(r)return {K:k,cells:r,checks,safe:opts.length}
 }throw Error("singletons");
}
// Independent machine synthesis for K<=3: enumerate updater for each
// (tag,action,observed bit) and output, then greatest relation on (world,tag).
// Search only output assignments consistent with at least one initial state.
// Enumerates K^(K*e*2) transitions, 2^(K*e*2) output labels; small K<=2 controls.
function independent(M,K){
 let slots=K*M.e*2,choices=(2*K)**slots,tested=0;
 for(let z=0;z<choices;z++){
  let v=z,T=Array.from({length:slots},()=>{let x=v%(2*K);v=Math.floor(v/(2*K));return [x%2,Math.floor(x/2)]});
  let R=Array.from({length:K},()=> (1<<M.n)-1),changed=true;
  while(changed){changed=false;for(let k=0;k<K;k++)for(let x of ix(R[k],M.n)){
   let ok=true;for(let a=0;a<M.e;a++){let [f,y]=T[(k*M.e+a)*2+M.obs[a][x]];if(f!==M.out[a][x]||!(R[y]>>M.next[a][x]&1)){ok=false;break}}
   if(!ok){R[k]^=1<<x;changed=true}
  }}
  tested++;
  if(R.reduce((a,b)=>a|b,0)===(1<<M.n)-1)return {ok:true,tested};
 }return {ok:false,tested};
}
function verify(M,r,H){
 let checks=0,reachable=new Set(),initial=Array.from({length:M.n},(_,x)=>r.cells.findIndex(c=>c.S>>x&1));
 function go(x,k,h){A(k>=0&&r.cells[k].S>>x&1,"invariant");reachable.add(x+":"+k);if(!h)return;
  for(let a=0;a<M.e;a++){let o=r.cells[k].R.find(z=>z.a===a&&z.o===M.obs[a][x]);A(o&&o.f===M.out[a][x]&&r.cells[o.to].S>>M.next[a][x]&1,"transition");checks++;go(M.next[a][x],o.to,h-1)}
 }for(let x=0;x<M.n;x++)go(x,initial[x],H);
 return {checks,overlapVisited:Array.from({length:M.n},(_,x)=>[...reachable].filter(k=>k.startsWith(x+":")).length).some(k=>k>1),initial}
}
let cases=0,strict=0,checks=0,witness=null,oracleCases=0,machineTests=0,replayChecks=0;
for(let t=0;t<1200;t++){
 const M=make(3+rnd(3),2),r=solve(M),p=solve(M,true);
 A(r.K<=p.K,"cover upper");checks+=r.checks+p.checks;
 let z=verify(M,r,4);replayChecks+=z.checks;
 if(r.K<p.K){strict++;if(!witness){witness={M,cover:r,partition:p,replay:z}}}
 if(t<45||r.K<p.K&&oracleCases<90){
  const k=Math.min(r.K,2),b=independent(M,k);A(b.ok===(r.K<=k),"independent machine");machineTests+=b.tested;oracleCases++;
 }
 cases++
}
A(witness,"no strict witness");
// Explicit compatibility is nontransitive: one request, observations
// separate x0/x2 from x1, and outputs distinguish x0/x2.
const M={n:3,e:1,obs:[[0,1,0]],out:[[0,0,1]],next:[[0,1,2]]};
A(successor(M,3)&&successor(M,6)&&!successor(M,5),"not equivalence");
return {scope:"Exact closed-cover synthesis for finite deterministic world transducers, total public actions and paid observations, protected outputs, unlimited cyclic continuation, finite mutable labels. All worlds initially encodable; no public history or physical costs. Overlap allows different labels for same hidden state via different histories. Independent machine enumeration for K<=2.",cases,strict,checks,oracleCases,machineTests,replayChecks,witness,nontransitive:M};
}
console.log(JSON.stringify(closedCovers(),null,2));
