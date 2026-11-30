/* Exact cohort DP with page cache, scratch, checkpoint and restore. */
function physicalPolicy(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},pop=x=>{let n=0;for(;x;x&=x-1)n++;return n},INF=1e15,ix=(U,n)=>Array.from({length:n},(_,i)=>i).filter(i=>U>>i&1);
let seed=0x187ace45;function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
const state=(r=-1,c=-1,k=0)=>[r,c,k],key=s=>s.join(":");
function model(W,F,cost,o={}){return {W,F,cost,N:W.length,P:W[0].length,T:F.length,weight:o.weight??W.map(()=>1),cap:o.cap??1,scratch:o.scratch??W[0].length,K:o.K??1,checkpoint:o.checkpoint??false,restore:o.restore??1,write:o.write??1,evict:o.evict??0}}
function cohorts(M,S){
 const G=new Map();for(let w=0;w<M.N;w++){const [r,c,k]=S[w],v=r<0?"-":M.W[w][r],id=key(S[w])+":"+v;if(!G.has(id))G.set(id,{U:0,s:S[w]});G.get(id).U|=1<<w}return [...G.values()]
}
function groups(M,U,p){const G=new Map();for(const w of ix(U,M.N)){const v=M.W[w][p];G.set(v,(G.get(v)||0)|(1<<w))}return [...G.entries()]}
function resolved(M,U,t){const w=ix(U,M.N);return w.every(x=>M.F[t][x]===M.F[t][w[0]])}
function mass(M,U){return ix(U,M.N).reduce((a,w)=>a+M.weight[w],0)}
function available(M,t,p,s){const a=M.cost[t][p]??INF,b=s[1]===p?M.restore:INF;return a<=b?{cost:a,kind:"source"}:{cost:b,kind:"restore"}}
function solve(M,policy="optimal"){
 const memo=new Map(),bestPlan=new Map();let planCount=0,localStates=0,mergeEvents=0;
 const allowCache=policy!=="forget",allowCheckpoint=allowCache&&M.checkpoint&&policy!=="no_checkpoint",early=policy==="earliest";
 function local(t,U,s){
  const init=s[0]<0?0:1<<s[0],lm=new Map();
  function rec(U,mask){
   const id=U+":"+mask;if(lm.has(id))return lm.get(id);
   localStates++;let R=new Map();const ok=resolved(M,U,t),w0=ix(U,M.N)[0];
   function offer(c,arr,tree){const id=ix(U,M.N).map(w=>key(arr[w])).join("|"),old=R.get(id);if(!old||c<old.cost)R.set(id,{cost:c,arr,tree})}
   if(ok){
    const terminal=t===M.T-1,rs=terminal||!allowCache||M.cap===0?[-1]:[-1,...ix(mask,M.P)],cs=terminal||!allowCheckpoint?[-1]:[...new Set([-1,s[1],...ix(mask,M.P)])],ks=terminal||!allowCache?[0]:Array.from({length:M.K},(_,i)=>i);
    for(const r of rs)for(const c of cs)for(const k of ks){
     A(c===-1||c===s[1]||(mask>>c&1),"checkpoint availability");
     const out=state(r,c,k),a=Array(M.N).fill(null);for(const w of ix(U,M.N))a[w]=out;
     const write=c>=0&&c!==s[1]?M.write:0,evict=!terminal&&s[0]>=0&&s[0]!==r?M.evict:0;
     offer(mass(M,U)*(write+evict),a,{op:"commit",value:M.F[t][w0],out,write,evict})
    }
   }
   if(!(ok&&(early||t===M.T-1))&&pop(mask)<M.scratch){
    for(let p=0;p<M.P;p++)if(!(mask>>p&1)){
     const a=available(M,t,p,s);if(a.cost===INF)continue;
     const V=groups(M,U,p).map(([v,u])=>[v,rec(u,mask|1<<p)]);
     if(V.some(([,m])=>!m.size))continue;
     function combine(i,c,arr,branches){
      if(i===V.length){offer(c+mass(M,U)*a.cost,arr,{op:"read",p,kind:a.kind,cost:a.cost,branches});return}
      const [v,Q]=V[i];for(const q of Q.values()){const next=arr.slice();for(let j=0;j<M.N;j++)if(q.arr[j])next[j]=q.arr[j];combine(i+1,c+q.cost,next,{...branches,[v]:q.tree})}
     }combine(0,0,Array(M.N).fill(null),{});
    }
   }
   lm.set(id,R);planCount+=R.size;return R;
  }return rec(U,init)
 }
 function V(t,S){
  if(t===M.T)return 0;
  const id=t+"#"+S.map(key).join("|");if(memo.has(id))return memo.get(id);
  const G=cohorts(M,S),L=G.map(g=>local(t,g.U,g.s));let best=INF,choice=null;
  function combine(i,c,arr,trees){
   if(i===G.length){const total=c+V(t+1,arr);if(total<best){best=total;choice={arr,trees}}return}
   for(const v of L[i].values()){if(c+v.cost>=best)continue;const next=arr.slice();for(let j=0;j<M.N;j++)if(v.arr[j])next[j]=v.arr[j];combine(i+1,c+v.cost,next,[...trees,v.tree])}
  }if(L.every(l=>l.size))combine(0,0,Array(M.N).fill(null),[]);
  memo.set(id,best);if(choice)bestPlan.set(id,choice);return best;
 }
 const start=Array.from({length:M.N},()=>state()),cost=V(0,start);
 if(cost===INF)return {cost:null,states:memo.size,localStates,planCount};
 let S=start,weighted=0,stages=[],perWorld=Array.from({length:M.N},()=>({source:0,restore:0,writes:0,evictions:0,readCost:0,writeCost:0,evictCost:0,peakScratch:0}));
 for(let t=0;t<M.T;t++){
  const g=cohorts(M,S),ch=bestPlan.get(t+"#"+S.map(key).join("|"));A(ch,"trace plan");let next=Array(M.N),commits=[];
  for(let i=0;i<g.length;i++)for(const w of ix(g[i].U,M.N)){
   let mask=S[w][0]<0?0:1<<S[w][0],tree=ch.trees[i],stat=perWorld[w];stat.peakScratch=Math.max(stat.peakScratch,pop(mask));
   while(tree.op==="read"){
    const p=tree.p;A(!(mask>>p&1),"repeat");const a=available(M,t,p,S[w]);A(a.kind===tree.kind&&a.cost===tree.cost,"illegal read");mask|=1<<p;A(pop(mask)<=M.scratch,"scratch capacity");
    stat.peakScratch=Math.max(stat.peakScratch,pop(mask));stat[tree.kind]++;stat.readCost+=tree.cost;tree=tree.branches[M.W[w][p]];A(tree,"observed branch");
   }
   A(tree.value===M.F[t][w],"output parity");
   const [r,c,k]=tree.out;A(r<0||mask>>r&1,"resident availability");A(c<0||c===S[w][1]||mask>>c&1,"restore handle");A(k>=0&&k<M.K,"tag");
   stat.writes+=+(c>=0&&c!==S[w][1]);stat.writeCost+=tree.write;stat.evictions+=+(S[w][0]>=0&&S[w][0]!==r&&t!==M.T-1);stat.evictCost+=tree.evict;
   next[w]=tree.out;commits.push({w,output:tree.value});
  }
  A(next.every((s,w)=>key(s)===key(ch.arr[w])),"state replay");const g2=cohorts(M,next);if(g2.length<g.length)mergeEvents++;
  stages.push({cohorts:g.length,nextCohorts:g2.length,states:next,commits,trees:ch.trees});S=next
 }
 for(let w=0;w<M.N;w++){const s=perWorld[w];weighted+=M.weight[w]*(s.readCost+s.writeCost+s.evictCost)}
 A(weighted===cost,"policy cost replay");return {cost,mean:cost/mass(M,(1<<M.N)-1),states:memo.size,localStates,planCount,mergeEvents,perWorld,stages}
}
// Independent last-stage enumerator with explicit world arrays and tree enumeration.
function independent(M,early=false){
 A(M.T===2&&M.P<=2,"reference scope");
 const N=M.N,initial=Array.from({length:N},(_,i)=>i),cost=(t,p,c)=>Math.min(M.cost[t][p]??INF,p===c?M.restore:INF),subtotal=(X,c)=>X.reduce((a,w)=>a+M.weight[w]*c,0);
 function last(X,r,c,paid=[]){
  if(X.every(w=>M.F[1][w]===M.F[1][X[0]]))return 0;
  let b=INF;for(let p=0;p<M.P;p++)if(p!==r&&!paid.includes(p)&&(r<0?0:1)+paid.length<M.scratch){
   const a=cost(1,p,c);if(a===INF)continue;const by=[...new Set(X.map(w=>M.W[w][p]))].map(v=>X.filter(w=>M.W[w][p]===v));b=Math.min(b,subtotal(X,a)+by.reduce((s,Y)=>s+last(Y,r,c,[...paid,p]),0))
  }return Math.min(INF,b)
 }
 let best=INF,leaves=0;
 function consider(leavesArr,first){
  const choice=Array(N);
  function go(i,c){
   if(i===leavesArr.length){const cells=[];for(let w=0;w<N;w++){let [r,h,k]=choice[w],v=r<0?-1:M.W[w][r],z=cells.find(x=>x.r===r&&x.h===h&&x.k===k&&x.v===v);if(!z){z={r,h,k,v,X:[]};cells.push(z)}z.X.push(w)}
    const total=c+cells.reduce((s,z)=>s+last(z.X,z.r,z.h),0);best=Math.min(best,total);leaves++;return}
   const {X,paid}=leavesArr[i];for(const r of M.cap?[-1,...paid]:[-1])for(const h of M.checkpoint?[-1,...paid]:[-1])for(let k=0;k<M.K;k++){for(const w of X)choice[w]=[r,h,k];go(i+1,c+(h<0?0:subtotal(X,M.write)))}
  }go(0,first)
 }
 function enumerate(X,paid){
  const out=[],ok=X.every(w=>M.F[0][w]===M.F[0][X[0]]);
  if(ok)out.push({leaves:[{X,paid}],cost:0});
  if(!(ok&&early)&&paid.length<M.scratch)for(let p=0;p<M.P;p++)if(!paid.includes(p)&&M.cost[0][p]!==null){
   const V=[...new Set(X.map(w=>M.W[w][p]))].map(v=>enumerate(X.filter(w=>M.W[w][p]===v),[...paid,p]));
   function combine(i,a,c){if(i===V.length){out.push({leaves:a,cost:c+subtotal(X,M.cost[0][p])});return}for(const z of V[i])combine(i+1,a.concat(z.leaves),c+z.cost)}
   if(V.every(v=>v.length))combine(0,[],0)
  }return out
 }
 for(const v of enumerate(initial,[]))consider(v.leaves,v.cost);
 return {cost:best>=INF?null:best,leaves}
}
const W=[[0,0],[0,1],[1,0],[1,1]],X=W.map(w=>w[0]),Y=W.map(w=>w[1]),P=W.map(w=>w[0]^w[1]),C=W.map(()=>0),Z=W.map(w=>w[0]*w[1]);
const examples=[];
function example(name,M,policies){
 const results={};for(const p of policies)results[p]=solve(M,p);
 if(M.T===2&&M.P<=2){const a=independent(M),b=independent(M,true);A(a.cost===results.optimal.cost&&(!results.earliest||b.cost===results.earliest.cost),"independent example");results.independent={optimal:a,earliest:b}}
 examples.push({name,model:M,results});
}
example("voluntary_from_resolved_root",model(W,[C,Y],[[1,1],[1,4]],{K:1,cap:1,scratch:2}),["optimal","earliest","forget"]);
example("free_reordering_erases_early_gap",model(W,[X,P],[[1,1],[1,4]],{K:1,cap:1,scratch:2}),["optimal","earliest","forget"]);
example("summary_and_cache",model(W,[X,P],[[1,1],[1,4]],{K:2,cap:1,scratch:2}),["optimal","earliest","forget"]);
example("expired_source_checkpoint",model([[0],[1],[2],[3]],[[0,0,0,0],[0,1,2,3]],[[1],[null]],{K:1,cap:0,scratch:1,checkpoint:true,write:1,restore:2}),["optimal","earliest","no_checkpoint","forget"]);
example("nonlinear_future_and_checkpoint",model(W,[Z,P],[[1,1],[null,3]],{K:1,cap:1,scratch:2,checkpoint:true,write:1,restore:1,evict:1}),["optimal","earliest","no_checkpoint"]);
example("three_stage_eviction",model(W,[X,P,Y],[[1,9],[9,1],[9,9]],{K:1,cap:1,scratch:2,evict:1}),["optimal","earliest","forget"]);
const m=examples[0].results;A(m.optimal.cost===4&&m.earliest.cost===16&&m.forget.cost===16,"strict voluntary");
const r=examples[1].results;A(r.optimal.cost===r.earliest.cost&&r.optimal.cost<r.forget.cost,"reordering");
const q=examples[3].results;A(q.optimal.mean===13/4&&q.earliest.cost===null&&q.no_checkpoint.cost===null,"restore necessary: "+JSON.stringify([q.optimal.cost,q.earliest.cost,q.no_checkpoint.cost]));
let cases=0,strict=0,bruteLeaves=0,checkpointCases=0;
for(let t=0;t<24;t++){
 const F=[W.map(()=>rng(3)),W.map(()=>rng(3))],opts={K:1+(t%4===0),cap:t%5===0?0:1,scratch:2,checkpoint:t%6===0,restore:1+rng(3),write:1+rng(3),weight:W.map(()=>1+rng(3))};
 const M=model(W,F,[[1+rng(3),1+rng(3)],[1+rng(6),t%3===0?null:1+rng(6)]],opts);
 const a=solve(M),b=solve(M,"earliest"),ra=independent(M),rb=independent(M,true);
 A(a.cost===ra.cost&&b.cost===rb.cost,"independent random "+t);
 strict+=+(a.cost!==null&&(b.cost===null||a.cost<b.cost));cases++;bruteLeaves+=ra.leaves+rb.leaves;checkpointCases+=+opts.checkpoint;
}
return {scope:"Exact finite expected cost with immutable versioned pages, explicit resident IDs/values, charged checkpoint writes/restores, capacity on page slots, bounded scratch per stage, K extra memory labels, no free history; actual policies replayed. Exogenous stage and cost, at most one read of a page per stage, eviction only at stage boundary; no physical latency or native I/O.",examples,cases,strict,bruteLeaves,checkpointCases};
}
console.log(JSON.stringify(physicalPolicy(),null,2));
