/* Symbolic failure-language quotient and adaptive multi-obligation synthesis. */
function failureLanguage(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},pop=x=>{let s=0;for(;x;x&=x-1)s++;return s};
let seed=0x94c91a35;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>8)%n}
function model(t){
 let n=4+rnd(4),p=4+rnd(3),D=3,k=t%3,H=2+(t%5===0?1:0),a=4;
 let v=Array.from({length:n},()=>rnd(1<<p)),bad=Array.from({length:n},()=>rnd(1<<(a-1))),dom=Array.from({length:p},()=>rnd(1<<D)),price=Array.from({length:p},()=>1+rnd(4));
 if(t%2===0){dom[0]=0;price[0]=1}
 if(t%4===0){v=v.concat(v);bad=bad.concat(bad);n=v.length}
 let menu=Array.from({length:H},()=>Array.from({length:2},()=>Array.from({length:a},(_,i)=>i).filter(i=>i===a-1?t%7!==0:rnd(4)!==0)));
 let cost=Array.from({length:H},()=>Array.from({length:2},()=>Array.from({length:a},(_,i)=>i===a-1?6+rnd(5):rnd(5))));
 return {n,p,D,k,H,a,v,bad,dom,price,menu,cost}
}
function scenarios(M){
 let S=[];for(let x=0;x<M.n;x++)for(let f=0;f<1<<M.D;f++)if(pop(f)<=M.k){
  let clean=0;for(let i=0;i<M.p;i++)if(!(f&M.dom[i]))clean|=1<<i;
  S.push({x,f,clean,value:M.v[x]&clean,bad:M.bad[x]})
 }return S
}
function diagram(M,S){
 let nodes=[],intern=new Map(),applyMemo=new Map(),restrictMemo=new Map(),summemo=new Map(),ops=0,restrictOps=0;
 function add(k,obj){if(!intern.has(k)){intern.set(k,nodes.length);nodes.push(obj)}return intern.get(k)}
 const term=m=>add("t"+m,{m}),zero=term(0);
 function mk(i,l,h){return l===h?l:add([i,l,h].join(","),{i,l,h})}
 function OR(a,b){
  ops++;if(a===b||b===zero)return a;if(a===zero)return b;if(a>b)[a,b]=[b,a];let k=a+","+b;if(applyMemo.has(k))return applyMemo.get(k);
  let u=nodes[a],v=nodes[b],z;
  if(u.m!==undefined&&v.m!==undefined)z=term(u.m|v.m);
  else {let i=Math.min(u.i??Infinity,v.i??Infinity);z=mk(i,OR(u.i===i?u.l:a,v.i===i?v.l:b),OR(u.i===i?u.h:a,v.i===i?v.h:b))}
  applyMemo.set(k,z);return z
 }
 let root=zero;
 for(let h of S){let r=term(1|(h.bad<<1));for(let i=M.p-1;i>=0;i--)if(h.clean>>i&1)r=(h.value>>i&1)?mk(i,zero,r):mk(i,r,zero);root=OR(root,r)}
 let buildOps=ops,buildAllocated=nodes.length;
 function restrict(r,i,b){
  restrictOps++;let k=[r,i,b].join(",");if(restrictMemo.has(k))return restrictMemo.get(k);let n=nodes[r],z=n.m!==undefined||n.i>i?r:n.i===i?(b?n.h:n.l):mk(n.i,restrict(n.l,i,b),restrict(n.h,i,b));restrictMemo.set(k,z);return z
 }
 function summary(r){if(summemo.has(r))return summemo.get(r);let n=nodes[r],z=n.m??(summary(n.l)|summary(n.h));summemo.set(r,z);return z}
 function reachable(r){let s=new Set();function go(i){if(s.has(i))return;s.add(i);let n=nodes[i];if(n.m===undefined){go(n.l);go(n.h)}}go(r);return s.size}
 function value(z){let r=root;while(nodes[r].m===undefined){let n=nodes[r];r=(z>>n.i&1)?n.h:n.l}return nodes[r].m}
 return {root,zero,restrict,summary,value,reachable,stats:()=>({buildOps,buildAllocated,allAllocated:nodes.length,liveRoot:reachable(root),restrictOps})}
}
function solve(M,S,D=null){
 let memo=new Map(),states=0,calls=0,hits=0,labels=0;
 function V(t,q,paid,X){
  calls++;if(t===M.H)return {v:0,act:{done:true}};
  const k=[t,q,paid,D?X:X.join(",")].join("|");if(memo.has(k)){hits++;return memo.get(k)}states++;
  let bits=D?D.summary(X):X.reduce((z,i)=>z|1|(S[i].bad<<1),0);
  A(bits&1,"nonempty");labels=Math.max(labels,D?D.reachable(X):X.length);
  let best=Infinity,act=null;
  for(let a of M.menu[t][q])if(!(bits>>(a+1)&1)){
   let r=V(t+1,(q+a+1)%2,paid,X),v=M.cost[t][q][a]+r.v;
   if(v<best){best=v;act={emit:a,next:r.act}}
  }
  for(let i=0;i<M.p;i++)if(!(paid>>i&1)){
   let G=[];
   for(let b=0;b<2;b++){let Y=D?D.restrict(X,i,b):X.filter(j=>!(S[j].clean>>i&1)||(S[j].value>>i&1)===b);
    if(D?Y!==D.zero:Y.length)G.push([b,Y])}
   // Only skip when acquisition gives identical residual semantic state.
   if(G.every(([,Y])=>D?Y===X:Y.join()===X.join()))continue;
   let w=0,ch={},ok=true;for(let [b,Y] of G){let r=V(t,q,paid|1<<i,Y);if(!Number.isFinite(r.v)){ok=false;break}w=Math.max(w,r.v);ch[b]=r.act}
   if(ok&&M.price[i]+w<best){best=M.price[i]+w;act={read:i,ch}}
  }
  let r={v:best,act};memo.set(k,r);return r
 }
 let z=V(0,0,0,D?D.root:S.map((_,i)=>i));return {value:Number.isFinite(z.v)?z.v:null,act:z.act,states,calls,hits,labels}
}
function replay(M,S,act){
 let checks=0,leaves=0;
 function go(t,q,paid,U,a){
  if(t===M.H){A(a.done,"terminal");leaves++;return 0}
  if(a.emit!==undefined){A(M.menu[t][q].includes(a.emit)&&U.every(x=>!(x.bad>>a.emit&1)),"unsafe program");checks++;return M.cost[t][q][a.emit]+go(t+1,(q+a.emit+1)%2,paid,U,a.next)}
  let i=a.read;A(!(paid>>i&1),"repeat");let w=0;for(let b=0;b<2;b++){let Y=U.filter(x=>!(x.clean>>i&1)||(x.value>>i&1)===b);if(Y.length){A(a.ch[b],"missing branch");w=Math.max(w,go(t,q,paid|1<<i,Y,a.ch[b]))}}return M.price[i]+w
 }
 return {cost:go(0,0,0,S,act),checks,leaves}
}
let cases=0,feasible=0,fullStates=0,bddStates=0,strict=0,scenarioCount=0,rootNodes=0,buildOps=0,buildAllocated=0,allAllocated=0,restrictOps=0,transcripts=0,replayLeaves=0,replayChecks=0,peakExplicit=0,peakBDD=0,witness=null,details=[];
for(let t=0;t<120;t++){
 let M=model(t),S=scenarios(M),D=diagram(M,S),a=solve(M,S),b=solve(M,S,D);
 for(let z=0;z<1<<M.p;z++){let v=S.filter(x=>(z&x.clean)===x.value).reduce((s,x)=>s|1|(x.bad<<1),0);A(v===D.value(z),"language");transcripts++}
 A(a.value===b.value,"value mismatch");
 if(b.act){let r=replay(M,S,b.act);A(r.cost===b.value,"replay");feasible++;replayLeaves+=r.leaves;replayChecks+=r.checks}
 let d=D.stats();cases++;scenarioCount+=S.length;rootNodes+=d.liveRoot;buildOps+=d.buildOps;buildAllocated+=d.buildAllocated;allAllocated+=d.allAllocated;restrictOps+=d.restrictOps;fullStates+=a.states;bddStates+=b.states;strict+=+(b.states<a.states);peakExplicit=Math.max(peakExplicit,a.labels);peakBDD=Math.max(peakBDD,b.labels);
 if(!witness&&b.states<a.states)witness={M,full:a.states,symbolic:b.states,value:b.value,diagram:d,policy:b.act};
 details.push({t,n:M.n,p:M.p,k:M.k,H:M.H,scenarios:S.length,rootNodes:d.liveRoot,value:b.value,full:a.states,symbolic:b.states})
}
// Pure label lower bound: any map from all 2^p transcripts to failure bits
// can be represented by one singleton world per transcript. Distinct maps
// with all transcripts feasible require distinct exact language states.
return {scope:"Immutable binary page alphabet, fixed persistent silent overlapping faults, multiple successive obligations with program-dependent public continuation, exact common success, all costs and menus determined by public state. Multi-terminal ordered decision diagram of feasible transcripts and failure languages built by cube union; explicit scenarios optimizer and independent replay. No version changes, probabilities or fault-dependent prices in theorem.",cases,feasible,fullStates,bddStates,strict,scenarioCount,rootNodes,buildOps,buildAllocated,allAllocated,restrictOps,transcripts,replayLeaves,replayChecks,peakExplicit,peakBDD,witness,details,versionFalsifier:{worlds:["x","y"],initialFeasible:[0],initialBad:[],write:"same receipt changes target only in y",afterWriteBad:[[],[0]],conclusion:"equality of current languages not a right congruence under arbitrary mutation"}}
}
console.log(JSON.stringify(failureLanguage(),null,2));
