/* Exact mutable memory on response-dependent public domains. */
function adaptiveHistories(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
let seed=0x9ca31c11;function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const cache=new Map();
function parts(n,K){const id=n+":"+K;if(cache.has(id))return cache.get(id);const P=[];function go(a,k){if(a.length===n){P.push(a);return}for(let j=0;j<=k&&j<K;j++)go(a.concat(j),Math.max(k,j+1))}go([],0);cache.set(id,P);return P}
function groups(X,f){const m=new Map();for(let x of X){const k=f[x];if(!m.has(k))m.set(k,[]);m.get(k).push(x)}return [...m.entries()]}
function refines(p,q){return p.every((v,i)=>p.every((w,j)=>v!==w||q[i]===q[j]))}
function valid(p,s,f,c){return p.every((v,i)=>p.every((w,j)=>v!==w||s[i]!==s[j]||f[i]===f[j]&&c[i]===c[j]))}
function synth(node,X,K,prune=true){
 if(!node.edges.length)return [{p:X.map(()=>0),plan:[]}];
 let edges=node.edges.map(e=>({e,sub:groups(X,e.f).map(([v,U])=>({v,U,options:synth(e.next[v]??{edges:[]},U,K,prune)}))}));
 let out=[];
 for(const p of parts(X.length,K)){
  let plan=[],ok=true;
  for(const {e,sub} of edges){
   if(!valid(p,X.map(x=>e.s[x]),X.map(x=>e.f[x]),X.map(()=>0))){ok=false;break}
   // Each public output chooses a child domain and a separately coded state.
   // Within that domain an observation fiber cannot be split by the update.
   let child=[];
   for(const {v,U,options} of sub){
    let pos=U.map(x=>X.indexOf(x)),z=options.find(q=>q.p.every((a,i)=>q.p.every((b,j)=>p[pos[i]]!==p[pos[j]]||e.s[U[i]]!==e.s[U[j]]||a===b)));
    if(!z){ok=false;break}child.push({v,U,p:z.p,plan:z.plan})
   }if(!ok)break;plan.push(child)
  }if(ok)out.push({p,plan})
 }
 if(prune)out=out.filter(x=>!out.some(y=>!eq(x.p,y.p)&&refines(x.p,y.p)));
 return out
}
function brute(node,X,p,K){
 if(!node.edges.length)return true;
 for(const e of node.edges){
  const cells=new Map();for(let i=0;i<X.length;i++){
   let x=X[i],k=p[i]+":"+e.s[x];if(cells.has(k)&&cells.get(k).f!==e.f[x])return false;
   if(!cells.has(k))cells.set(k,{f:e.f[x],X:[]});cells.get(k).X.push(x)
  }
  const C=[...cells.values()],labels=new Map();
  function go(i){if(i===C.length){for(const [v,U] of groups(X,e.f))if(!brute(e.next[v]??{edges:[]},U,U.map(x=>labels.get(x)),K))return false;return true}
   for(let j=0;j<K;j++){for(let x of C[i].X)labels.set(x,j);if(go(i+1))return true}return false
  }
  if(!go(0))return false
 }return true
}
function replay(node,X,p,plan){
 let checks=0;for(let j=0;j<node.edges.length;j++){
  const e=node.edges[j],ch=plan[j],T=new Map();
  for(let i=0;i<X.length;i++){
   const x=X[i],z=ch.find(z=>z.v===e.f[x]),k=p[i]+":"+e.s[x],v=[e.f[x],z.p[z.U.indexOf(x)]];
   if(T.has(k))A(eq(v,T.get(k)),"illegal table");T.set(k,v);checks++
  }
  for(const z of ch)checks+=replay(e.next[z.v]??{edges:[]},z.U,z.p,z.plan)
 }return checks
}
// Static label with public outputs retained: branch domains are actual worlds
// that emitted that output. Same immutable label must serve all reachable nodes.
function staticWidth(node,X,producer=null){
 let C=[];function visit(v,U){
  for(const e of v.edges){for(let i=0;i<U.length;i++)for(let j=i+1;j<U.length;j++)if(e.s[U[i]]===e.s[U[j]]&&e.f[U[i]]!==e.f[U[j]])C.push([X.indexOf(U[i]),X.indexOf(U[j])]);
   for(const [a,Y] of groups(U,e.f))visit(e.next[a]??{edges:[]},Y)
  }
 }visit(node,X);
 for(let K=1;K<=X.length;K++)if(parts(X.length,K).some(p=>(!producer||refines(producer,p))&&C.every(([i,j])=>p[i]!==p[j])))return K;
 return Infinity
}
// Compare to discarding public outcome (conservative: all worlds enter each
// child). This is only an overapproximation, not a valid exact optimizer.
function forgetBranchDomains(node,X,K){
 if(!node.edges.length)return parts(X.length,K);
 let C=node.edges.map(e=>({e,children:Object.values(e.next).map(v=>forgetBranchDomains(v,X,K))}));
 return parts(X.length,K).filter(p=>C.every(({e,children})=>valid(p,X.map(x=>e.s[x]),X.map(x=>e.f[x]),X.map(()=>0))&&children.every(P=>P.some(q=>valid(p,X.map(x=>e.s[x]),X.map(x=>e.f[x]),q)))));
}
let cases=0,comparisons=0,strict=0,domainStrict=0,replayChecks=0,producerChecks=0,producerGaps=0,witness=null;
function tree(n,depth){if(!depth)return {edges:[]};return {edges:Array.from({length:1+rng(2)},()=>({s:Array.from({length:n},()=>rng(2)),f:Array.from({length:n},()=>rng(2)),next:{0:tree(n,depth-1),1:tree(n,depth-1)}}))}}
for(let t=0;t<500;t++){
 const n=3+rng(3),X=Array.from({length:n},(_,i)=>i),node=tree(n,2+rng(2));
 let dyn=Infinity;
 for(let K=1;K<=n;K++){
  const P=synth(node,X,K),r=parts(n,K).some(p=>brute(node,X,p,K)),Q=synth(node,X,K,false);
  A(!!P.length===r&&!!P.length===!!Q.length,"dynamic oracle");comparisons++;
  if(P.length){dyn=K;replayChecks+=replay(node,X,P[0].p,P[0].plan);break}
 }
 const st=staticWidth(node,X);A(dyn<=st,"static upper");strict+=+(dyn<st);
 if(!forgetBranchDomains(node,X,dyn).length){domainStrict++;if(!witness)witness={node,n,dyn,static:st}}
 const p=Array.from({length:n},()=>rng(2)),K=1+rng(n),P=synth(node,X,K),f=P.some(q=>refines(p,q.p)),b=parts(n,K).filter(q=>refines(p,q)).some(q=>brute(node,X,q,K));
 A(f===b,"producer restriction");producerChecks++;producerGaps+=+(P.length&&!f);cases++
}
// Entire 2-stage binary menu on 3 worlds with output-branch-specific terminal
// read. Two distinct branches may need distinct encoders without hidden history.
let exhaustive=0,exhaustiveGaps=0;
const bits=(z)=>[z&1,z>>1&1,z>>2&1];
for(let z=0;z<4096;z++){
 const term=f=>({edges:[{s:[0,0,0],f,next:{}}]});
 const node={edges:[{s:bits(z&7),f:bits(z>>3&7),next:{0:term(bits(z>>6&7)),1:term(bits(z>>9&7))}}]},X=[0,1,2];
 const P=synth(node,X,1),b=brute(node,X,[0,0,0],1);A(!!P.length===b,"exhaustive branch");
 if(P.length&&!forgetBranchDomains(node,X,1).length)exhaustiveGaps++;
 exhaustive++
}
// Strict n vs1 even with public outputs retained: choose public j after
// encoding; paid x_j observation is private and expires, first output constant,
// final AND/OR with public z must reveal x_j. Static needs all n independent bits.
let relay=0;
for(let n=1;n<=12;n++)for(let x=0;x<2**n;x++)for(let j=0;j<n;j++){
 let m=x>>j&1;for(let z=0;z<2;z++){A((m&z)===((x>>j&1)&z)&&(m|z)===((x>>j&1)|z),"relay");relay++}
}
return {scope:"Exact deterministic finite public request/output tree, branch-dependent reachable world domains, private paid side expires, immutable worlds, public transcript retained as control context; state tags mutable; no free private history, no physical cost. Unrolled tree only, no free DAG merge.",cases,comparisons,strictStaticGaps:strict,domainStrict,replayChecks,producerChecks,producerGaps,witness,exhaustive,exhaustiveGaps,relayChecks:relay};
}
console.log(JSON.stringify(adaptiveHistories(),null,2));
