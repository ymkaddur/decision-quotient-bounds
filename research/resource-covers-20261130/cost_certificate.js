/* Exact uniform worst-path acquisition certificates for a fixed finite controller. */
function costCertificate(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)};
let seed=0x5ca78b13;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function reachable(G,I){
 const S=new Set(I),todo=I.slice();while(todo.length){for(let e of G[todo.pop()])if(!S.has(e.v)){S.add(e.v);todo.push(e.v)}}return [...S].sort((a,b)=>a-b)
}
// Integer rho = p/q. Shift by qc-p. All reachable cycles must have
// nonpositive shifted weight. Least nonnegative potential is longest
// shifted path including length zero, with arbitrary stopping vertex.
function certify(G,I,p,q){
 const R=reachable(G,I),D=G.map(()=>0);let rounds=0,updates=0;
 for(let t=0;t<R.length;t++){
  const N=D.slice();let changed=false;
  for(let u of R)for(let {v,c} of G[u])if(N[u]<q*c-p+D[v]){N[u]=q*c-p+D[v];changed=true;updates++}
  rounds++;
  if(!changed)return {ok:true,potential:D,constant:Math.max(...I.map(u=>D[u])),rounds,updates,R};
  if(t===R.length-1)return {ok:false,rounds,updates,R};
  for(let u of R)D[u]=N[u]
 }throw Error("loop")
}
function cycles(G,I){
 let R=reachable(G,I),C=[];
 for(let s of R){function go(u,seen,c,l){for(let e of G[u]){
  if(e.v===s)C.push([c+e.c,l+1]);else if(e.v>s&&!seen.has(e.v)){seen.add(e.v);go(e.v,seen,c+e.c,l+1);seen.delete(e.v)}
 }}go(s,new Set([s]),0,0)}return C
}
function brutePaths(G,I,p,q,L){
 let b=0,n=0;function go(u,c,l){b=Math.max(b,c);n++;if(l===L)return;for(let e of G[u])go(e.v,c+q*e.c-p,l+1)}
 for(let i of I)go(i,0,0);return {constant:b,n}
}
let cases=0,cyclesChecked=0,pathsChecked=0,valid=0,invalid=0,minChecks=0;
for(let t=0;t<450;t++){
 const n=2+rnd(5),G=Array.from({length:n},()=>Array.from({length:1+rnd(2)},()=>({v:rnd(n),c:rnd(7)}))),I=[rnd(n)],p=rnd(13),q=1+rnd(3);
 const r=certify(G,I,p,q),C=cycles(G,I),ok=C.every(([c,l])=>q*c<=p*l);A(r.ok===ok,"cycle oracle");cyclesChecked+=C.length;
 if(ok){valid++;for(let u of r.R)for(let {v,c} of G[u])A(r.potential[u]>=q*c-p+r.potential[v],"certificate");let b=brutePaths(G,I,p,q,r.R.length-1);A(r.constant===b.constant,"least initial slack");pathsChecked+=b.n;minChecks++}else invalid++;
 cases++
}
const alternating=[[{v:1,c:0}],[{v:0,c:2}]],trueCert=certify(alternating,[0,1],1,1),quotient=[[{v:0,c:0},{v:0,c:2}]],falseCert=certify(quotient,[0],1,1);
A(trueCert.ok&&trueCert.constant===1&&!falseCert.ok,"spurious cost cycle");
// Same functional response; different priors, optimal reader changes.
// A compulsory one-reader protocol; outcome exact and equal in both worlds.
const cost=[[0,8],[6,0]],priors=[[9,1],[1,9]],actions=priors.map(m=>[0,1].map(a=>m.reduce((s,v,w)=>s+v*cost[w][a],0)));
A(actions[0][0]<actions[0][1]&&actions[1][1]<actions[1][0],"posterior");
return {scope:"Uniform affine worst-path cost certificate for fixed finite controller product graph; exact cycle criterion, least nonnegative slack potential; rational rates. No synthesis of arbitrary stochastic average-cost games or physical measurements.",cases,cyclesChecked,pathsChecked,valid,invalid,minChecks,alternating:{trueCert,falseCert},posterior:{cost,priors,weightedActionCosts:actions}};
}
console.log(JSON.stringify(costCertificate(),null,2));
