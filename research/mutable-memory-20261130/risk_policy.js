/* Pareto exact causal physical acquisition with deadlines. */
function riskPolicy(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},pop=x=>{let n=0;for(;x;x&=x-1)n++;return n},ix=(U,n)=>Array.from({length:n},(_,i)=>i).filter(i=>U>>i&1);
let seed=0x9de537a3;function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const state=(r=-1,c=-1,k=0)=>[r,c,k],key=s=>s.join(":");
function model(o){const N=o.W.length,P=o.W[0].length,T=o.F.length;return {N,P,T,W:o.W,F:o.F,S:o.S??o.F.map(()=>Array(N).fill(0)),src:o.src,cap:o.cap??1,K:o.K??1,ck:o.ck??false,restore:o.restore??[2,2],write:o.write??[1,1],evict:o.evict??[0,0],scratch:o.scratch??P,deadline:o.deadline??Array(T).fill(100),mass:o.mass??Array(N).fill(1),compute:o.compute??[],native:o.native??-1}}
function group(M,U,fn){const g=new Map();for(const w of ix(U,M.N)){const k=fn(w);g.set(k,(g.get(k)||0)|(1<<w))}return [...g.entries()]}
function cohorts(M,t,S){return group(M,(1<<M.N)-1,w=>{let [r,c,k]=S[w];return key(S[w])+":"+(r<0?"-":M.W[w][r])+":"+M.S[t][w]}).map(([v,U])=>({U,s:S[ix(U,M.N)[0]],v}))}
const zeros=n=>Array(n).fill(0),plus=(a,b)=>a.map((v,i)=>v+b[i]),le=(a,b)=>a.every((v,i)=>v<=b[i]);
function pareto(list,v){if(list.some(x=>le(x.cost,v.cost)))return;for(let i=list.length-1;i>=0;i--)if(le(v.cost,list[i].cost))list.splice(i,1);list.push(v)}
function getActions(M,t,s,mask){
 const out=[];for(let p=0;p<M.P;p++)if(!(mask>>p&1)){
  if(M.src[t][p])out.push({p,type:p===M.native?"native":"read",c:M.src[t][p][0],l:M.src[t][p][1]});
  if(s[1]===p)out.push({p,type:"restore",c:M.restore[0],l:M.restore[1]});
  for(const z of M.compute)if(z.p===p&&z.parents.every(i=>mask>>i&1))out.push({p,type:"compute",c:z.c,l:z.l});
 }
 return out;
}
function solve(M,policy="all",independent=false){
 const memo=new Map();let localNodes=0,localTrees=0,globalCandidates=0,pruned=0;
 const allowCache=policy!=="forget",allowCk=allowCache&&M.ck&&policy!=="no_checkpoint",early=policy==="earliest";
 function local(t,U,s){
  const init=s[0]<0?0:1<<s[0],memoL=new Map();
  function rec(U,mask,time){
   if(time>M.deadline[t])return [];
   const id=U+":"+mask+":"+time;
   if(!independent&&memoL.has(id))return memoL.get(id);
   localNodes++;const R=independent?[]:new Map(),ws=ix(U,M.N),ok=ws.every(w=>M.F[t][w]===M.F[t][ws[0]]);
   function offer(v){
    localTrees++;
    if(independent){R.push(v);return}
    const k=ws.map(w=>key(v.arr[w])).join("|"),old=R.get(k)??[];
    const n=old.length;pareto(old,v);if(old.length<=n)pruned++;
    R.set(k,old);
   }
   if(ok){
    const end=t===M.T-1,rs=end||!allowCache||M.cap===0?[-1]:[-1,...ix(mask,M.P)],cs=end||!allowCk?[-1]:[...new Set([-1,s[1],...ix(mask,M.P)])],ks=end||!allowCache?[0]:Array.from({length:M.K},(_,i)=>i);
    for(const r of rs)for(const c of cs)for(const k of ks){
     const write=c>=0&&c!==s[1]?M.write:[0,0],evict=!end&&s[0]>=0&&s[0]!==r?M.evict:[0,0],lat=write[1]+evict[1];
     if(time+lat>M.deadline[t])continue;
     const a=Array(M.N).fill(null),C=zeros(M.N);for(const w of ws){a[w]=state(r,c,k);C[w]=write[0]+evict[0]}
     offer({arr:a,cost:C,tree:{op:"commit",out:state(r,c,k),f:M.F[t][ws[0]],write,evict}})
    }
   }
   if(!(ok&&(early||t===M.T-1))&&pop(mask)<M.scratch){
    for(const act of getActions(M,t,s,mask)){
     if(time+act.l>M.deadline[t])continue;
     // Legal compute is explicitly defined as a function of its paid parent values.
     if(act.type==="compute"){const z=M.compute.find(z=>z.p===act.p&&z.parents.every(i=>mask>>i&1));const H=group(M,U,w=>z.parents.map(i=>M.W[w][i]).join(","));A(H.every(([,u])=>ix(u,M.N).every(w=>M.W[w][act.p]===M.W[ix(u,M.N)[0]][act.p])),"compute contract")}
     const V=group(M,U,w=>M.W[w][act.p]).map(([v,u])=>[v,rec(u,mask|1<<act.p,time+act.l)]);
     if(V.some(([,L])=>!L.length))continue;
     function combine(i,arr,C,branches){
      if(i===V.length){const D=C.slice();for(const w of ws)D[w]+=act.c;offer({arr,cost:D,tree:{op:"acquire",...act,branches}});return}
      const [v,L]=V[i];for(const q of L){const a=arr.slice();for(const w of ws)if(q.arr[w])a[w]=q.arr[w];combine(i+1,a,plus(C,q.cost),{...branches,[v]:q.tree})}
     }combine(0,Array(M.N).fill(null),zeros(M.N),{})
    }
   }
   const result=independent?R:[...R.values()].flat();if(!independent)memoL.set(id,result);return result
  }return rec(U,init,0)
 }
 function suffix(t,S){
  if(t===M.T)return [{cost:zeros(M.N),plan:[]}];
  const id=t+"#"+S.map(key).join("|");if(!independent&&memo.has(id))return memo.get(id);
  const G=cohorts(M,t,S),Ls=G.map(g=>local(t,g.U,g.s)),R=[];
  function combine(i,arr,C,trees){
   if(i===G.length){
    for(const z of suffix(t+1,arr)){
     const v={cost:plus(C,z.cost),plan:[{next:arr,trees},...z.plan]};globalCandidates++;pareto(R,v)
    }return
   }
   for(const z of Ls[i]){const a=arr.slice();for(let w=0;w<M.N;w++)if(z.arr[w])a[w]=z.arr[w];combine(i+1,a,plus(C,z.cost),trees.concat(z.tree))}
  }if(Ls.every(x=>x.length))combine(0,Array(M.N).fill(null),zeros(M.N),[]);
  if(!independent)memo.set(id,R);return R
 }
 const start=Array.from({length:M.N},()=>state()),R=suffix(0,start);
 const expected=v=>v.reduce((s,x,i)=>s+x*M.mass[i],0),worst=v=>Math.max(...v);
 if(!R.length)return {feasible:false,localNodes,localTrees,globalCandidates};
 const bestE=R.reduce((a,b)=>expected(b.cost)<expected(a.cost)||expected(b.cost)===expected(a.cost)&&worst(b.cost)<worst(a.cost)?b:a),bestW=R.reduce((a,b)=>worst(b.cost)<worst(a.cost)||worst(b.cost)===worst(a.cost)&&expected(b.cost)<expected(a.cost)?b:a);
 function replay(z){
  let S=start,stats=M.W.map(()=>({reads:0,native:0,restore:0,recompute:0,writes:0,evictions:0,price:0,latency:[],peakScratch:0}));
  for(let t=0;t<M.T;t++){const G=cohorts(M,t,S),p=z.plan[t],next=Array(M.N);
   for(let j=0;j<G.length;j++)for(const w of ix(G[j].U,M.N)){
    const st=stats[w];let mask=S[w][0]<0?0:1<<S[w][0],lat=0,tr=p.trees[j],vals=new Map();if(S[w][0]>=0)vals.set(S[w][0],M.W[w][S[w][0]]);st.peakScratch=Math.max(st.peakScratch,pop(mask));
    while(tr.op==="acquire"){
     const a=getActions(M,t,S[w],mask).find(a=>a.p===tr.p&&a.type===tr.type&&a.c===tr.c&&a.l===tr.l);A(a,"replay legality");
     mask|=1<<a.p;A(pop(mask)<=M.scratch,"scratch");lat+=a.l;st.price+=a.c;st.peakScratch=Math.max(st.peakScratch,pop(mask));
     st[a.type==="read"?"reads":a.type==="compute"?"recompute":a.type]++;let value;if(a.type==="compute"){const z=M.compute.find(z=>z.p===a.p&&z.parents.every(i=>vals.has(i)));A(z&&z.parents.length===2,"defined AND recompute");value=vals.get(z.parents[0])*vals.get(z.parents[1]);A(value===M.W[w][a.p],"recompute result")}else value=M.W[w][a.p];vals.set(a.p,value);tr=tr.branches[value]
    }
    A(tr.f===M.F[t][w],"output");const [r,c,k]=tr.out;A(r<0||mask>>r&1,"resident");A(c<0||c===S[w][1]||mask>>c&1,"checkpoint");
    st.writes+=+(c>=0&&c!==S[w][1]);st.evictions+=+(t<M.T-1&&S[w][0]>=0&&r!==S[w][0]);lat+=tr.write[1]+tr.evict[1];st.price+=tr.write[0]+tr.evict[0];A(lat<=M.deadline[t],"latency");st.latency.push(lat);next[w]=tr.out
   }A(next.every((s,w)=>key(s)===key(p.next[w])),"state replay");S=next
  }
  A(stats.every((s,w)=>s.price===z.cost[w]),"cost replay");return stats
 }
 return {feasible:true,expectedCost:expected(bestE.cost),mean:expected(bestE.cost)/M.mass.reduce((s,x)=>s+x,0),minimax:worst(bestW.cost),expectedVector:bestE.cost,minimaxVector:bestW.cost,expectedWorst:worst(bestE.cost),minimaxMean:expected(bestW.cost)/M.mass.reduce((s,x)=>s+x,0),frontier:R.map(x=>x.cost).sort((a,b)=>a.join(",").localeCompare(b.join(","))),expectedReplay:replay(bestE),minimaxReplay:replay(bestW),configs:memo.size,localNodes,localTrees,globalCandidates,pruned};
}
// Independent mode disables all local map/Pareto reduction and all configuration memoization.
// It enumerates complete policies, only pruning completed suffix cost vectors.
const W=[[0,0],[0,1],[1,0],[1,1]],X=W.map(w=>w[0]),Y=W.map(w=>w[1]),Z=W.map(w=>w[0]*w[1]),P=W.map(w=>w[0]^w[1]),C=W.map(()=>0);
const examples=[];
function run(name,M,policies=["all","earliest","forget"],check=true){
 const out={};for(const p of policies)out[p]=solve(M,p);
 if(check){let b=solve(M,"all",true);A(out.all.feasible===b.feasible&&(!b.feasible||JSON.stringify(out.all.frontier)===JSON.stringify(b.frontier)),"independent "+name);out.independent={feasible:b.feasible,globalCandidates:b.globalCandidates,localTrees:b.localTrees}}
 examples.push({name,model:M,results:out});return out
}
run("deadline_tradeoff",model({W,F:[C,Y],src:[[[1,4],[1,4]],[[1,1],[6,1]]],deadline:[1,1]}));
run("voluntary_and_expiry",model({W,F:[C,Y],src:[[[1,1],[1,1]],[[2,1],null]],deadline:[2,2],cap:1}));
run("checkpoint_and_metadata",model({W:[[0],[1],[2],[3]],F:[C,[0,1,2,3]],src:[[[1,1]],[null]],cap:0,ck:true,deadline:[2,2],restore:[2,2],write:[1,1]}),["all","earliest","no_checkpoint"]);
const WW=W.map(w=>[...w,w[0]*w[1],w[0]+2*w[1]]);
run("compute_or_native",model({W:WW,F:[Z,P],src:[[[1,1],[1,1],[4,1],[5,1]],[[2,2],[2,2],[4,1],[3,1]]],native:3,compute:[{p:2,parents:[0,1],c:0,l:1}],deadline:[3,2],scratch:3,cap:1}),["all","earliest","forget"],false);
// Required derived AND page after source expires; computation materializes same page.
run("recompute_versus_restore",model({W:WW,F:[P,Z],src:[[[1,1],[1,1],[1,1],null],[[1,1],[1,1],null,[5,1]]],native:3,compute:[{p:2,parents:[0,1],c:1,l:1}],cap:1,ck:true,deadline:[4,3],scratch:3}),["all","earliest","no_checkpoint"],false);
let cases=0,globalLeaves=0,strictRisk=0,deadlineChanges=0,tradeoff=null,strictEarly=0;
for(let t=0;t<45;t++){
 const w=[[0,0],[0,1],[1,0]],F=[w.map(()=>rng(3)),w.map(()=>rng(3))],S=[w.map(()=>rng(2)),w.map(()=>rng(2))],src=F.map(()=>[[1+rng(5),1+rng(3)],[1+rng(5),1+rng(3)]]);
 if(t%6===0)src[1][1]=null;
 const M=model({W:w,F,S,src,cap:t%5?1:0,K:1+(t%4===0),ck:t%7===0,deadline:[2+rng(4),2+rng(4)],mass:[1+rng(4),1+rng(4),1+rng(4)],scratch:2});
 const a=solve(M),b=solve(M,"all",true),e=solve(M,"earliest"),r=solve({...M,deadline:[100,100]});
 A(a.feasible===b.feasible&&(!a.feasible||JSON.stringify(a.frontier)===JSON.stringify(b.frontier)),"random complete enumeration");
 globalLeaves+=b.globalCandidates;cases++;
 if(a.feasible&&a.expectedWorst>a.minimax){strictRisk++;if(!tradeoff)tradeoff={M,a}}
 if(r.feasible&&(!a.feasible||r.expectedCost<a.expectedCost))deadlineChanges++;
 if(a.feasible&&(!e.feasible||a.expectedCost<e.expectedCost))strictEarly++;
}
if(!tradeoff){
 // A one-stage exact output with two possible correct read strategies: one
 // page separates the rare world early, another makes cheap expected branch.
 for(let t=0;t<500&&!tradeoff;t++){
  const w=[[0,0,0],[0,1,1],[1,0,1],[1,1,0]],M=model({W:w,F:[w.map(()=>rng(2)),w.map(()=>rng(2))],S:[w.map(()=>rng(2)),w.map(()=>rng(2))],src:Array.from({length:2},()=>Array.from({length:3},()=>[1+rng(6),1+rng(2)])),mass:[1,1,1,9],cap:1,K:1,scratch:2,deadline:[4,4]});
  const a=solve(M);if(a.feasible&&a.expectedWorst>a.minimax){tradeoff={M,a};strictRisk++}
 }
}
A(tradeoff,"risk witness absent");
return {scope:"Finite deterministic immutable worlds, paid page/restore/compute/native actions with exact output, explicit one resident page, checkpoint and K labels, per-stage deadlines, expected and minimax on same nondominated per-world vectors. Prices/time synthetic. Public side info per stage expires. Recompute only paid parent functions. Independent mode enumerates unpruned local trees without global memo, validates full frontier. No real H2D/latency.",cases,globalLeaves,strictRisk,deadlineChanges,strictEarly,examples,tradeoff:{model:tradeoff.M,expectedCost:tradeoff.a.expectedCost,mean:tradeoff.a.mean,expectedWorst:tradeoff.a.expectedWorst,minimax:tradeoff.a.minimax,minimaxMean:tradeoff.a.minimaxMean,expectedVector:tradeoff.a.expectedVector,minimaxVector:tradeoff.a.minimaxVector,frontier:tradeoff.a.frontier},dominanceFalsifier:{prefixA:[0,10],prefixB:[6,6],suffix:[10,0],localWorstA:10,localWorstB:6,totalWorstA:10,totalWorstB:16}};
}
console.log(JSON.stringify(riskPolicy(),null,2));
