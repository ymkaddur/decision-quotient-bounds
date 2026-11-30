/* Controlled closed covers with producer fibers and resource caps. */
function resourceCovers(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},ix=(s,n)=>Array.from({length:n},(_,i)=>i).filter(i=>s>>i&1),subset=(a,b)=>(a&b)===a;
let seed=0x5ca78931;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const old={n:3,E:2,obs:[[0,1,0],[0,0,0]],out:[[1,0,0],[0,0,0]],next:[[1,2,1],[2,1,0]]};
function partitions(n){let out=[];function go(p,k){if(p.length===n){out.push(Array.from({length:k},(_,j)=>p.reduce((s,v,i)=>s|((v===j?1:0)<<i),0)));return}for(let j=0;j<=k;j++)go(p.concat(j),Math.max(k,j+1))}go([],0);return out}
function obligations(M,S,e,a,cap){
 let G=new Map();for(let x of ix(S,M.n)){let z=M.act[e][a][x];if(!z.legal||z.lat>cap.lat||z.scratch>cap.scratch||z.price>cap.price)return null;
  let k=z.obs;if(G.has(k)&&G.get(k).out!==z.out)return null;
  if(!G.has(k))G.set(k,{obs:k,out:z.out,image:0});G.get(k).image|=1<<z.next
 }return [...G.values()]
}
function solve(M,init,cap,Kmax=M.n,disjoint=false){
 const all=(1<<M.n)-1,opts=[];let tests=0;
 for(let S=1;S<=all;S++){let R=Array.from({length:M.E},(_,e)=>M.act[e].map((_,a)=>({a,R:obligations(M,S,e,a,cap)})).filter(x=>x.R));if(R.every(x=>x.length))opts.push({S,R})}
 function check(C){tests++;if(init.some(F=>!C.some(c=>subset(F,c.S))))return null;
  let T=[];for(let c of C){let rows=[];for(let choices of c.R){let a=choices.find(z=>z.R.every(o=>C.some(v=>subset(o.image,v.S))));if(!a)return null;rows.push({a:a.a,R:a.R.map(o=>({...o,to:C.findIndex(v=>subset(o.image,v.S))}))})}T.push(rows)}
  return {K:C.length,cells:C.map(c=>c.S),T,init:init.map(F=>C.findIndex(c=>subset(F,c.S)))}
 }
 for(let k=1;k<=Kmax;k++){
  let C=[];function go(i,covered){if(C.length===k)return check(C);
   for(let j=i;j<opts.length;j++){let v=opts[j];if(disjoint&&(covered&v.S))continue;C.push(v);let z=go(j+1,covered|v.S);if(z)return z;C.pop()}return null
  }let r=go(0,0);if(r)return {...r,tests,safe:opts.length}
 }return {K:null,tests,safe:opts.length}
}
function verify(M,init,cap,r){
 if(r.K===null)return 0;let seen=new Set(),todo=[];
 init.forEach((F,i)=>ix(F,M.n).forEach(x=>todo.push([x,r.init[i]])));let n=0;
 while(todo.length){let [x,k]=todo.pop(),key=x+":"+k;if(seen.has(key))continue;seen.add(key);A(r.cells[k]>>x&1,"invariant");
  for(let e=0;e<M.E;e++){let t=r.T[k][e],z=M.act[e][t.a][x],o=t.R.find(o=>o.obs===z.obs);A(z.legal&&z.lat<=cap.lat&&z.scratch<=cap.scratch&&z.price<=cap.price&&o&&o.out===z.out&&(r.cells[o.to]>>z.next&1),"replay");todo.push([z.next,o.to]);n++}
 }return n
}
// Independent finite controller enumeration: choose action and response/update
// table for each memory/request/observation; greatest compatible relation by
// deletion, then require each initial producer fiber included in one relation.
function independent(M,init,cap,K){
 let table=[],slots=K*M.E,visited=0;
 function check(){
  let R=Array(K).fill((1<<M.n)-1),changed=true;visited++;
  while(changed){changed=false;for(let k=0;k<K;k++)for(let x of ix(R[k],M.n)){
   let ok=true;for(let e=0;e<M.E;e++){let t=table[k*M.E+e],z=M.act[e][t.a][x],p=t.R[z.obs];if(!z.legal||z.lat>cap.lat||z.scratch>cap.scratch||z.price>cap.price||p.out!==z.out||!(R[p.to]>>z.next&1)){ok=false;break}}
   if(!ok){R[k]^=1<<x;changed=true}
  }}
  return init.every(F=>R.some(S=>subset(F,S)))
 }
 function go(i){if(i===slots)return check();let e=i%M.E;for(let a=0;a<M.act[e].length;a++)for(let u=0;u<2*K;u++)for(let v=0;v<2*K;v++){
  table.push({a,R:[u,v].map(q=>({out:q%2,to:Math.floor(q/2)}))});if(go(i+1))return true;table.pop()
 }return false}
 return {ok:go(0),visited}
}
const cap={lat:1,scratch:1,price:3};
const M0={n:3,E:2,act:old.obs.map((row,e)=>[row.map((o,x)=>({obs:o,out:old.out[e][x],next:old.next[e][x],legal:true,lat:1,scratch:1,price:1}))])};
const initialCases=partitions(3).map(init=>{let r=solve(M0,init,cap),b=solve(M0,init,cap,3,true);verify(M0,init,cap,r);return {fibers:init,cover:r.K,partition:b.K,initial:r.init??null}});
A(initialCases.find(x=>x.fibers.length===1).cover===null,"blind impossible");
// Hypergraph obstruction: a single mark bit z and hidden type i. Every pair
// of types has a common affordable reader; all three don't. Type i's page
// i is stale and returns erasure. Deadline one read, exact z required.
// Model all successful reads as revealing z. A stale page returns constant
// obs 0 for both z, so even if read legal its belief cell is not safe.
const H={n:6,E:1,act:[Array.from({length:3},(_,a)=>Array.from({length:6},(_,x)=>({obs:(x>>1)===a?0:x&1,out:x&1,next:x,legal:true,lat:1,scratch:1,price:1})))]};
const fiber=[3,12,48];let pairFeasible=[];
for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)pairFeasible.push(solve(H,[fiber[i]|fiber[j]],cap,1).K);
const triple=solve(H,[63],cap,1),typed=solve(H,fiber,cap,3);
A(pairFeasible.every(x=>x===1)&&triple.K===null&&typed.K===2,"hypergraph");
let cases=0,comparisons=0,machineTests=0,strict=0,restricted=0,priceGaps=0,replayChecks=0,witness=null;
for(let t=0;t<400;t++){
 let n=3+rnd(2),E=1+(t%3===0),M={n,E,act:Array.from({length:E},()=>Array.from({length:2},()=>Array.from({length:n},(_,x)=>({obs:rnd(2),out:0,next:rnd(n),legal:rnd(7)!==0,lat:1+rnd(2),scratch:1+rnd(2),price:rnd(5)}))))};
 // Required output independent of action, not chosen by the algorithm.
 for(let e=0;e<E;e++){let f=Array.from({length:n},()=>rnd(2));for(let a of M.act[e])a.forEach((z,x)=>z.out=f[x])}
 let init=partitions(n)[rnd(partitions(n).length)],C={lat:2,scratch:2,price:4};
 let r=solve(M,init,C),p=solve(M,init,C,n,true),full=solve(M,Array.from({length:n},(_,i)=>1<<i),C),cheap=solve(M,init,{...C,price:2});
 if(r.K!==null){replayChecks+=verify(M,init,C,r);A(p.K===null||p.K>=r.K,"partition upper")}
 if(full.K!==null&&(r.K===null||r.K>full.K))restricted++;
 if(r.K!==null&&(p.K===null||r.K<p.K)){strict++;if(!witness)witness={M,init,C,cover:r,partition:p}}
 if(r.K!==null&&(cheap.K===null||cheap.K>r.K))priceGaps++;
 if(t<45&&E===1){for(let k=1;k<=2;k++){let a=solve(M,init,C,k),b=independent(M,init,C,k);A((a.K!==null)===b.ok,"controller enumeration");comparisons++;machineTests+=b.visited}}
 cases++
}
return {scope:"Controlled closed covers for finite deterministic hidden machines: common legal request/reader choice before paid observation, exact output, successor cell, latency/scratch/price cap per step. Initial producer fibers must be contained in cells; no free initial world. Independent exhaustive table enumeration on E=1,K<=2; unbounded horizon via reachable closure. Synthetic costs only.",initialCases,hypergraph:{pairFeasible,triple:triple.K,typed:typed.K,typedCells:typed.cells},cases,comparisons,machineTests,strict,restricted,priceGaps,replayChecks,witness};
}
console.log(JSON.stringify(resourceCovers(),null,2));
