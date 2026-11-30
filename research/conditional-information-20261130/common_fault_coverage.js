/* Exact common-success acquisition under persistent correlated fault domains. */
function commonFaultCoverage(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},pop=x=>{let s=0;for(;x;x&=x-1)s++;return s},sub=(a,b)=>(a&b)===a;
let seed=0x93d41b72;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
function minimize(a){let s=[...new Set(a)].sort((a,b)=>pop(a)-pop(b)||a-b),R=[];for(let x of s)if(!R.some(y=>sub(y,x)))R.push(x);return R.sort((a,b)=>a-b)}
function update(a,d,k){let r=[];for(let f of a){if(f&d)r.push(f);else for(let j=1;j<=d;j*=2)if(d&j&&pop(f|j)<=k)r.push(f|j)}return minimize(r)}
function solve(M,compact,first=false,maximal=false){
 let {n,p,D,k,v,ok,price,raw}=M,memo=new Map(),nodes=0,updates=0,maxSize=0;
 let Fs=Array.from({length:1<<D},(_,i)=>i).filter(i=>pop(i)<=k);
 let init=Array.from({length:n},()=>compact?[0]:maximal?Fs.filter(f=>pop(f)===k):Fs.slice());
 function common(S){let a=M.mask??7;for(let x=0;x<n;x++)if(S[x].length)a&=ok[x];return a}
 function V(S,paid){
  let key=paid+":"+JSON.stringify(S);if(memo.has(key))return memo.get(key);nodes++;maxSize=Math.max(maxSize,S.reduce((s,a)=>s+a.length,0));
  let c=common(S);if(c){let r={cost:0,act:{emit:c&-c}};memo.set(key,r);return r}
  let best=raw,act={raw:true};
  for(let i=0;i<p;i++)if(!(paid>>i&1)){
   let G=[];
   for(let z=0;z<2;z++){
    let T=S.map((a,x)=>z===v[x][i]?a.slice():compact?update(a,M.dom[i],k):a.filter(f=>f&M.dom[i]));
    if(T.some(a=>a.length)){G.push({z,T});updates++}
   }
   let val=price[i]+Math.max(...G.map(({T})=>V(T,paid|1<<i).cost));
   if(val<best){best=val;act={read:i,branches:Object.fromEntries(G.map(({z,T})=>[z,V(T,paid|1<<i).act]))}}
  }
  let r={cost:best,act};memo.set(key,r);return r
 }
 let r=V(init,0),paths=0;
 // replay exact explicit persistent fault scenarios, NOT the antichain.
 function replay(S,paid,act,cost){
  if(act.raw){paths++;return cost+raw}
  if(act.emit){A(S.every(({x})=>ok[x]&act.emit),"unsafe emission");paths++;return cost}
  let i=act.read;A(!(paid>>i&1),"repeat");let w=0;
  for(let z=0;z<2;z++){
   let T=S.filter(({x,f})=>v[x][i]===z||f&M.dom[i]);if(T.length){A(act.branches[z],"missing branch");w=Math.max(w,replay(T,paid|1<<i,act.branches[z],cost+price[i]))}
  }return w
 }
 let w=replay(Array.from({length:n},(_,x)=>Fs.map(f=>({x,f}))).flat(),0,r.act,0);A(w===r.cost,"replay cost");
 return {...r,nodes,updates,maxSize,paths}
}
function stat(M){
 const {n,p,D,k,v,ok,price,raw}=M,Fs=Array.from({length:1<<D},(_,i)=>i).filter(i=>pop(i)<=k);
 const bad=[];
 for(let s=1;s<1<<n;s++){
  let a=M.mask??7;for(let x=0;x<n;x++)if(s>>x&1)a&=ok[x];if(a)continue;
  if(!bad.some(t=>sub(t,s)))bad.push(s)
 }
 let clauses=[];
 for(let s of bad){
  const X=Array.from({length:n},(_,x)=>x).filter(x=>s>>x&1);
  function go(i,F){
   if(i===X.length){let d=0;for(let j=0;j<p;j++){
    let z=-1;for(let h=0;h<X.length;h++)if(!(F[h]&M.dom[j])){let a=v[X[h]][j];if(z>=0&&z!==a)d|=1<<j;z=a}
   }clauses.push(d);return}
   for(let f of Fs)go(i+1,F.concat(f))
  }go(0,[])
 }
 clauses=minimize(clauses);
 let best=raw,tests=0,feasible=0;
 for(let s=0;s<1<<p;s++){
  let a=clauses.every(d=>d&s);
  // independent enumerate all transcripts on selected pages.
  let b=true;
  for(let z=0;z<1<<p;z++)if(sub(z,s)){
   let a0=M.mask??7,live=false;
   for(let x=0;x<n;x++)if(Fs.some(f=>Array.from({length:p},(_,j)=>j).every(j=>!(s>>j&1)||v[x][j]===(z>>j&1)||f&M.dom[j]))){live=true;a0&=ok[x]}
   if(live&&!a0){b=false;break}
  }
  A(a===b,"hypergraph criterion");tests++;if(a){feasible++;best=Math.min(best,price.reduce((r,c,j)=>r+(s>>j&1?c:0),0))}
 }
 return {cost:best,tests,feasible,bad:bad.length,clauses:clauses.length,emptyClause:clauses.includes(0)}
}
let cases=0,staticTests=0,adaptiveStrict=0,nodes=[0,0,0],maxSizes=[0,0,0],clauseCount=0,paths=0,emptyClauses=0,witness=null,rawWins=0,earlyWins=0;
for(let t=0;t<160;t++){
 let n=3+rnd(3),p=4+rnd(2),D=3,k=t%3===0?0:1;
 let M={n,p,D,k,v:Array.from({length:n},()=>Array.from({length:p},()=>rnd(2))),ok:Array.from({length:n},()=>1+rnd(7)),price:Array.from({length:p},()=>1+rnd(4)),dom:Array.from({length:p},()=>rnd(8)),raw:4+rnd(6)};
 // Half of cases include an authenticated cheap pre-acquisition discriminator.
 if(t%2===0){M.dom[0]=0;M.price[0]=1}
 let a=solve(M,true),b=solve(M,false),c=stat(M),d=solve(M,false,false,true);A(a.cost===b.cost&&a.cost===d.cost&&a.cost<=c.cost,"optima");
 cases++;nodes[0]+=a.nodes;nodes[1]+=b.nodes;nodes[2]+=d.nodes;maxSizes[2]=Math.max(maxSizes[2],d.maxSize);maxSizes[0]=Math.max(maxSizes[0],a.maxSize);maxSizes[1]=Math.max(maxSizes[1],b.maxSize);
 staticTests+=c.tests;adaptiveStrict+=+(a.cost<c.cost);paths+=a.paths;clauseCount+=c.clauses;emptyClauses+=+c.emptyClause;rawWins+=+(a.cost===M.raw);earlyWins+=+(a.cost===0);
 if(!witness&&a.cost<c.cost)witness={M,a:a.cost,b:c.cost,policy:a.act};
}
// irreducible triple: pairwise successful but no common success.
const triple=[3,6,5];A((triple[0]&triple[1])&&(triple[1]&triple[2])&&(triple[0]&triple[2])&&!(triple[0]&triple[1]&triple[2]),"triple");
let exponential=[];for(let t=1;t<=8;t++){let F=[0];for(let j=0;j<t;j++)F=update(F,3<<(2*j),t);A(F.length===2**t,"antichain");exponential.push({domains:2*t,budget:t,labels:F.length})}
const S={n:4,p:3,D:0,k:0,mask:15,v:[[0,0,0],[0,1,0],[1,0,0],[1,0,1]],ok:[1,2,4,8],price:[1,1,1],dom:[0,0,0],raw:4};const sa=solve(S,true),sb=stat(S);A(sa.cost===2&&sb.cost===3,'adaptive separation');
const C={n:2,p:3,D:1,k:1,v:[[0,0,0],[1,1,1]],ok:[1,2],price:[1,1,1],dom:[1,1,1],raw:5};const ca=solve(C,true),cb=stat(C);A(ca.cost===5&&cb.emptyClause,'shared corruption');
return {maximalReduction:{scope:'For pure robust transcript feasibility under monotone arbitrary corruption, every legal F extends to size k, so only maximal fault assignments are needed. Costs, output and legal readers independent of F. Full replay still includes all legal F. Not probabilistic.',witness:{minimalA:[0],minimalB:[1,2],domains:2,budget:1,sameMaximal:[1,2]}},separations:{adaptive:{model:S,adaptive:sa.cost,static:sb.cost,policy:sa.act},sharedFault:{model:C,adaptive:ca.cost,emptyClause:cb.emptyClause}},scope:"Finite common-success relation, fixed hidden world and persistent at-most-k overlapping fault domains, per-page arbitrary corruption and one immutable read per page. Exact static hypergraph of minimal incompatible sets with per-world fault assignments vs explicit transcript enumeration; exact causal antichain and maximal-fault DP vs full fault-scenario DP, trusted raw fallback, independent replay. All costs synthetic; no learned model.",cases,staticTests,adaptiveStrict,nodes,maxSizes,clauseCount,paths,emptyClauses,rawWins,earlyWins,witness,triple,exponential}
}
console.log(JSON.stringify(commonFaultCoverage(),null,2));
