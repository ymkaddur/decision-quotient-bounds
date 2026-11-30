/* Signed tropical budget equivalence via potential reweighting. */
function signedAutomata(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},D=2,INF=Infinity,add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]),le=(a,b)=>a.every((v,i)=>v<=b[i]),key=a=>a.join(",");
let seed=0x5ca78b13;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function model(){
 const n=2,edges=Array.from({length:2},()=>Array.from({length:n},()=>Array.from({length:1+rnd(2)},()=>({y:rnd(n),w:[rnd(3),rnd(3)]}))));
 return {n,edges,init:[{x:0,w:[0,0]}],final:Array.from({length:n},()=>[rnd(2),rnd(2)])}
}
function gauge(M){
 let p=Array.from({length:M.n},()=>[rnd(9)-4,rnd(9)-4]);
 return {n:M.n,edges:M.edges.map(a=>a.map((E,x)=>E.map(e=>({y:e.y,w:add(e.w,sub(p[e.y],p[x]))})))),init:M.init.map(i=>({x:i.x,w:add(i.w,p[i.x])})),final:M.final.map((v,x)=>sub(v,p[x]))}
}
// All states in generated models have final cost; general use trim to
// reachable/coaccessible before taking suffix shortest distances.
function potentials(M){
 let h=M.final.map(a=>a.slice());
 for(let j=0;j<M.n;j++){
  let N=h.map(a=>a.slice()),change=false;
  for(let x=0;x<M.n;x++)for(let a of M.edges)for(let e of a[x])for(let d=0;d<D;d++){
   let z=e.w[d]+h[e.y][d];if(z<N[x][d]){N[x][d]=z;change=true}
  }
  if(!change)return h;
  if(j===M.n-1)return null;h=N
 }throw Error("potential")
}
function rewrite(M,h,L){
 let n=M.n,edges=M.edges.map(a=>a.map((E,x)=>E.map(e=>({y:e.y,w:add(e.w,sub(h[e.y],h[x]))})))),init=M.init.map(i=>({x:i.x,w:sub(add(i.w,h[i.x]),L)})),final=M.final.map((v,x)=>sub(v,h[x]));
 A([...edges.flat(2).map(e=>e.w),...init.map(i=>i.w),...final].every(v=>v.every(x=>x>=0)),"nonnegative");
 return {n,edges,init,final}
}
function pareto(V){let R=[];for(let v of V){if(R.some(x=>le(x,v)))continue;R=R.filter(x=>!le(v,x));R.push(v)}return R.sort((a,b)=>a[0]-b[0]||a[1]-b[1])}
function start(M,B){return Array.from({length:M.n},(_,x)=>pareto(M.init.filter(i=>i.x===x&&le(i.w,B)).map(i=>i.w)))}
function step(M,S,a,B){let Z=Array.from({length:M.n},()=>[]);for(let x=0;x<M.n;x++)for(let v of S[x])for(let e of M.edges[a][x]){let w=add(v,e.w);if(le(w,B))Z[e.y].push(w)}return Z.map(pareto)}
function output(M,S,B){return pareto(S.flatMap((V,x)=>V.map(v=>add(v,M.final[x])).filter(v=>le(v,B))))}
function direct(M,word,B){
 let P=M.init.map(x=>({...x}));for(let a of word)P=P.flatMap(p=>M.edges[a][p.x].map(e=>({x:e.y,w:add(p.w,e.w)})));
 return pareto(P.map(p=>add(p.w,M.final[p.x])).filter(w=>le(w,B)))
}
function equivalence(M,N,B){
 let h=potentials(M),k=potentials(N);if(!h||!k)return null;
 let L=Array.from({length:D},(_,d)=>Math.min(...M.init.map(i=>i.w[d]+h[i.x][d]),...N.init.map(i=>i.w[d]+k[i.x][d]))),K=sub(B,L);
 if(K.some(x=>x<0))return {same:true,states:1,witness:null,L,K,checks:0};
 let U=rewrite(M,h,L),V=rewrite(N,k,L),queue=[{a:start(U,K),b:start(V,K),w:[]}],seen=new Set(),checks=0,witness=null;
 for(let j=0;j<queue.length;j++){
  let {a,b,w}=queue[j],k0=JSON.stringify([a,b]);if(seen.has(k0))continue;seen.add(k0);
  let u=output(U,a,K).map(v=>add(v,L)),v=output(V,b,K).map(v=>add(v,L));checks++;
  if(w.length<=8){A(JSON.stringify(u)===JSON.stringify(direct(M,w,B))&&JSON.stringify(v)===JSON.stringify(direct(N,w,B)),"full run oracle")}
  if(JSON.stringify(u)!==JSON.stringify(v)){witness=w;break}
  for(let z=0;z<2;z++)queue.push({a:step(U,a,z,K),b:step(V,b,z,K),w:w.concat(z)})
 }
 return {same:witness===null,states:seen.size,witness,L,K,checks}
}
let cases=0,equal=0,different=0,states=0,wordChecks=0,negativeEdges=0,separator=null;
for(let t=0;t<120;t++){
 let M=model(),A0=gauge(M),B0=gauge(t%3===0?model():M),cap=[3,3],r=equivalence(A0,B0,cap);
 A(r&&(!(t%3)||r.same),"gauge equiv");equal+=+r.same;different+=+!r.same;states+=r.states;
 negativeEdges+=[...A0.edges.flat(2),...B0.edges.flat(2)].filter(x=>x.w.some(v=>v<0)).length;
 for(let z=0;z<32;z++){
  let w=Array.from({length:5},(_,i)=>z>>i&1),a=direct(A0,w,cap),b=direct(B0,w,cap);A(!r.same||JSON.stringify(a)===JSON.stringify(b),"bounded independent word");wordChecks++
 }
 if(!r.same&&!separator)separator={w:r.witness,originalA:direct(A0,r.witness,cap),originalB:direct(B0,r.witness,cap),L:r.L,K:r.K};
 cases++
}
// Negative refund loop: final cost on word a^n b^m = n-m.
// Threshold 0 language is not regular (Myhill-Nerode via a^i and b^i).
const bad={n:1,edges:[[[{y:0,w:[1,0]}]],[[{y:0,w:[-1,0]}]]],init:[{x:0,w:[0,0]}],final:[[0,0]]};
A(potentials(bad)===null,"negative cycle");
const delayed={n:3,edges:[[[{y:1,w:[5,0]}],[],[]],[[],[{y:2,w:[-4,0]}],[]]],init:[{x:0,w:[0,0]}],final:[[100,100],[100,100],[0,0]]};
A(JSON.stringify(direct(delayed,[0,1],[1,0]))==="[[1,0]]"&&potentials(delayed)!==null,"delayed refund");
return {scope:"Exact all-word comparison of capped vector-cost Pareto feasibility for finite weighted automata with no negative cycle in any cost coordinate on trimmed graph; signed transition costs via suffix potentials and common initial shift. Independent run enumeration on finite words and witnesses. Does not preserve causal adversarial decisions or intermediate prefix constraints unless explicitly checked.",cases,equal,different,states,wordChecks,negativeEdges,separator,negativeCycle:true,refundExample:{prefix:5,refund:-4,cap:1,final:1}}
}
console.log(JSON.stringify(signedAutomata(),null,2));
