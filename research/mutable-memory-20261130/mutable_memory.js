/* Exact mutable label synthesis on a finite public request tree. */
function mutableMemory(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
let seed=0x44cc10b1;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const cache=new Map();
function parts(n){if(cache.has(n))return cache.get(n);let out=[];function go(a,k){if(a.length===n){out.push(a);return}for(let j=0;j<=k;j++)go(a.concat(j),Math.max(k,j+1))}go([],0);cache.set(n,out);return out}
const count=p=>Math.max(...p)+1;
function refines(p,q){let seen=new Map();for(let x=0;x<p.length;x++){if(seen.has(p[x])&&seen.get(p[x])!==q[x])return false;seen.set(p[x],q[x])}return true}
function legal(p,S,F,next){return p.every((v,x)=>p.every((w,y)=>v!==w||S[x]!==S[y]||F[x]===F[y]&&next[x]===next[y]))}
function canonical(p){let m=new Map();return p.map(v=>{if(!m.has(v))m.set(v,m.size);return m.get(v)})}
function anti(P){return P.filter(p=>!P.some(q=>!same(p,q)&&refines(p,q)))}
function synth(node,n,K,{prune=true,localMin=false,producer=null}={}){
 const P=parts(n).filter(p=>count(p)<=K);
 function visit(v){
  if(v.edges.length===0)return {P:[Array(n).fill(0)],wit:new Map([[Array(n).fill(0).join(","),[]]])};
  const Cs=v.edges.map(e=>visit(e.child)),wit=new Map(),res=[];
  for(const p of P){
   let choice=[],ok=true;
   for(let j=0;j<v.edges.length;j++){
    const e=v.edges[j],c=Cs[j].P.find(c=>legal(p,e.s,e.f,c));
    if(!c){ok=false;break}choice.push({p:c,sub:Cs[j].wit.get(c.join(","))})
   }
   if(ok){res.push(p);wit.set(p.join(","),choice)}
  }
  let R=prune?anti(res):res;
  if(localMin&&R.length){let k=Math.min(...R.map(count));R=R.filter(p=>count(p)===k)}
  return {P:R,wit}
 }
 const v=visit(node),p=v.P.find(p=>producer===null||refines(producer,p));
 return p?{p,plan:v.wit.get(p.join(",")),frontier:v.P.length}:null;
}
function replay(node,plan,p,n){let tests=0;
 function visit(v,plan,p){
  for(let j=0;j<v.edges.length;j++){
   const e=v.edges[j],ch=plan[j],table=new Map();
   for(let x=0;x<n;x++){
    let k=p[x]+":"+e.s[x],z=[e.f[x],ch.p[x]];
    if(table.has(k))A(same(table.get(k),z),"noncausal table");else table.set(k,z)
   }
   for(let x=0;x<n;x++)A(same(table.get(p[x]+":"+e.s[x]),[e.f[x],ch.p[x]]),"replay");
   tests+=n;visit(e.child,ch.sub,ch.p)
  }
 }visit(node,plan,p);return tests;
}
function staticWidth(node,n){const E=[];function get(v){for(const e of v.edges){E.push(e);get(e.child)}}get(node);return Math.min(...parts(n).filter(p=>E.every(e=>legal(p,e.s,e.f,p))).map(count))}
function independent(node,n,K,producer=null){
 let visits=0;
 function choose(v,p){
  visits++;
  for(const e of v.edges){
   let C=new Map();
   for(let x=0;x<n;x++){
    let key=p[x]+":"+e.s[x];if(!C.has(key))C.set(key,{f:e.f[x],X:[]});
    const c=C.get(key);if(c.f!==e.f[x])return false;c.X.push(x);
   }
   const G=[...C.values()];let z=Array(n).fill(0);
   function go(i){if(i===G.length)return choose(e.child,z.slice());for(let j=0;j<K;j++){for(const w of G[i].X)z[w]=j;if(go(i+1))return true}return false}
   if(!go(0))return false;
  }return true
 }
 const P=parts(n).filter(p=>count(p)<=K&&(producer===null||refines(producer,p)));
 return {ok:P.some(p=>choose(node,p)),visits};
}
const terminal=()=>({edges:[]});
const chain=E=>E.reduceRight((child,e)=>({edges:[{...e,child}]}),terminal());
let exhaustive=0,comparisons=0,visits=0,staticGaps=0,antichainChecks=0,replayChecks=0,localWitness=null;
const bits=(n,m)=>Array.from({length:n},(_,i)=>m>>i&1);
for(let z=0;z<4096;z++){
 const E=[{s:bits(3,z&7),f:bits(3,z>>3&7)},{s:bits(3,z>>6&7),f:bits(3,z>>9&7)}],v=chain(E);
 let dyn=3;
 for(let k=1;k<=2;k++){
  const r=synth(v,3,k),b=independent(v,3,k),r2=synth(v,3,k,{prune:false});
  A(!!r===b.ok&&!!r===!!r2,"finite equivalence");visits+=b.visits;comparisons++;antichainChecks++;
  if(r){dyn=Math.min(dyn,k);replayChecks+=replay(v,r.plan,r.p,3)}
 }
 if(dyn<staticWidth(v,3))staticGaps++;
 exhaustive++;
}
function randomTree(n,depth){if(!depth)return terminal();return {edges:Array.from({length:1+rnd(2)},()=>({s:Array.from({length:n},()=>rnd(3)),f:Array.from({length:n},()=>rnd(3)),child:randomTree(n,depth-1)}))}}
let random=0,branchGaps=0,producerChecks=0,producerImpossible=0;
for(let t=0;t<500;t++){
 const n=4+rnd(2),v=randomTree(n,2+rnd(2)),p=canonical(Array.from({length:n},()=>rnd(n)));
 let k=1+rnd(n),r=synth(v,n,k),b=independent(v,n,k);A(!!r===b.ok,"branch independent");visits+=b.visits;comparisons++;
 const c=synth(v,n,k,{producer:p}),d=independent(v,n,k,p);A(!!c===d.ok,"producer");producerChecks++;producerImpossible+=+(!!r&&!c);visits+=d.visits;
 if(r){replayChecks+=replay(v,r.plan,r.p,n);if(k<staticWidth(v,n))branchGaps++}
 random++;
}
for(let t=0;t<20000&&!localWitness;t++){
 const n=5,v=randomTree(n,2),K=2+rnd(2),r=synth(v,n,K),l=synth(v,n,K,{localMin:true});
 if(r&&!l){let b=independent(v,n,K);A(b.ok,"local witness");localWitness={n,K,tree:v,witness:r,staticWidth:staticWidth(v,n),independentVisits:b.visits};replayChecks+=replay(v,r.plan,r.p,n)}
}
const long=[];
for(let n=2;n<=12;n++){
 let N=2**n,conflicts=0,stepChecks=0;
 // Largest differing index gives a static conflict. Verify all pairs only n<=8.
 if(n<=8)for(let x=0;x<N;x++)for(let y=x+1;y<N;y++){
  let t=31-Math.clz32(x^y),s=t+1<n?((x>>(t+1)&1)===(y>>(t+1)&1)):true;A(s,"largest index");conflicts++
 }
 for(let x=0;x<N;x++){
  let tag=x&1;
  for(let t=0;t<n;t++){
   let s=t+1<n?x>>(t+1)&1:0;
   // protected nonlinear pair AND,OR, determines current bit given side bit.
   let y=[tag&s,tag|s],raw=[(x>>t&1)&s,(x>>t&1)|s];A(same(y,raw),"mutable relay");
   tag=s;stepChecks++;
  }
 }long.push({n,staticBits:n,dynamicBits:1,stepChecks,staticConflictsChecked:conflicts});
}
// C5: one edge per stage, side information unique outside edge; current output
// disambiguates edge, next label computed from (label,side) without free history.
const E=[];for(let i=0;i<5;i++){let j=(i+1)%5;E.push({s:[0,1,2,3,4].map(x=>x===j?i:x),f:[0,1,2,3,4].map(x=>+(x===j))})}
const C=chain(E),r=synth(C,5,2);A(r&&staticWidth(C,5)===3&&!synth(C,5,1),"C5 mutable");
return {scope:"Finite deterministic public request tree, immutable worlds, side information revealed per edge then expires, exact outputs and mutable labels; all future request branches required; encoder sees world or paid producer partition. No physical cost. Tree not DAG merge; side info not free in production.",exhaustive,random,comparisons,visits,staticGaps,branchGaps,antichainChecks,replayChecks,producerChecks,producerImpossible,localWitness,relay:long,C5:{staticLabels:3,dynamicLabels:2,replay:replay(C,r.plan,r.p,5)}};
}
console.log(JSON.stringify(mutableMemory(),null,2));
