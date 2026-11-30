/* Exact robust expected-cost synthesis under observable adaptive requests. */
function observableGame(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},ix=(U,n)=>Array.from({length:n},(_,i)=>i).filter(i=>U>>i&1),sum=a=>a.reduce((s,v)=>s+v,0);
let seed=0x9fe5a12b;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function group(U,N,f){let m=new Map();for(let x of ix(U,N)){let k=f(x);m.set(k,(m.get(k)||0)|1<<x)}return [...m.values()]}
function make(W,F,price,o={}){return {W,F,price,N:W.length,T:F.length,E:F[0].length,mass:o.mass??W.map(()=>1),lat:o.lat??price.map(x=>x.map(y=>y.map(v=>v===null?null:1))),deadline:o.deadline??F.map(()=>3),K:o.K??1,cap:o.cap??1,init:o.init??W.map(()=>[-1,0]),publicCost:o.publicCost??false}}
const key=s=>s.join(":");
function synth(M,prune=true){
 let memo=new Map(),local=0,global=0,states=0;
 const mass=U=>sum(ix(U,M.N).map(w=>M.mass[w]));
 function cohort(U,Z){return group(U,M.N,w=>key(Z[w])+":"+(Z[w][0]<0?"-":M.W[w][Z[w][0]]))}
 function trees(t,e,U,r,k){
  function go(U,paid,elapsed){
   if(elapsed>M.deadline[t])return [];
   local++;let R=[],ws=ix(U,M.N),f=M.F[t][e],ok=ws.every(w=>f[w]===f[ws[0]]);
   if(ok){
    const rs=t===M.T-1||!M.cap?[-1]:[-1,...ix(paid,2)],ks=t===M.T-1?[0]:Array.from({length:M.K},(_,i)=>i);
    for(let p of rs)for(let k of ks){
     let Z=Array(M.N).fill(null),C=Array(M.N).fill(0),O=Array(M.N).fill(null);
     for(let w of ws){Z[w]=[p,k];O[w]=f[w]}
     R.push({Z,C,O,tree:{commit:true,r:p,k,f:f[ws[0]]}})
    }
   }
   for(let p=0;p<2;p++)if(!(paid>>p&1)&&M.price[t][e][p]!==null&&elapsed+M.lat[t][e][p]<=M.deadline[t]){
    let B=group(U,M.N,w=>M.W[w][p]).map(V=>[V,go(V,paid|1<<p,elapsed+M.lat[t][e][p])]);
    if(B.some(x=>!x[1].length))continue;
    function combine(i,Z,C,O,branches){
     if(i===B.length){let c=C.slice();for(let w of ws)c[w]+=M.price[t][e][p];R.push({Z,C:c,O,tree:{read:p,branches}});return}
     const [V,L]=B[i],v=M.W[ix(V,M.N)[0]][p];
     for(let x of L){let z=Z.slice(),c=C.slice(),o=O.slice();for(let w of ix(V,M.N)){z[w]=x.Z[w];c[w]=x.C[w];o[w]=x.O[w]}combine(i+1,z,c,o,{...branches,[v]:x.tree})}
    }combine(0,Array(M.N).fill(null),Array(M.N).fill(0),Array(M.N).fill(null),{})
   }
   if(!prune)return R;
   let D=new Map();
   for(let v of R){let k=ws.map(w=>key(v.Z[w])+":"+v.O[w]+(M.publicCost?":"+v.C[w]:"")).join("|"),L=D.get(k)??[];
    if(!L.some(x=>ws.every(w=>x.C[w]<=v.C[w]))){L=L.filter(x=>!ws.every(w=>v.C[w]<=x.C[w]));L.push(v);D.set(k,L)}
   }return [...D.values()].flat()
  }return go(U,r<0?0:1<<r,0)
 }
 function V(t,U,Z){
  if(t===M.T)return {value:0,menu:[]};
  let ws=ix(U,M.N),id=t+"#"+U+"#"+ws.map(w=>key(Z[w])).join("|");if(prune&&memo.has(id))return memo.get(id);states++;
  let menu=[];
  for(let e=0;e<M.E;e++){
   let G=cohort(U,Z),Ls=G.map(V=>{let [r,k]=Z[ix(V,M.N)[0]];return trees(t,e,V,r,k)}),best=Infinity,chosen=null;
   function combine(i,Z2,C,O,Ts){
    if(i===G.length){
     global++;
     let Bs=group(U,M.N,w=>O[w]+(M.publicCost?":"+C[w]:"")),children=[],total=sum(ws.map(w=>M.mass[w]*C[w]));
     for(let B of Bs){let v=V(t+1,B,Z2);total+=v.value;children.push({U:B,menu:v.menu})}
     if(total<best){best=total;chosen={e,Z2,C,O,trees:Ts,children}}
     return
    }
    for(let x of Ls[i]){let z=Z2.slice(),c=C.slice(),o=O.slice();for(let w of ix(G[i],M.N)){z[w]=x.Z[w];c[w]=x.C[w];o[w]=x.O[w]}combine(i+1,z,c,o,Ts.concat(x.tree))}
   }
   if(Ls.every(x=>x.length))combine(0,Array(M.N).fill(null),Array(M.N).fill(0),Array(M.N).fill(null),[]);
   menu.push({value:best,plan:chosen})
  }
  let value=Math.max(...menu.map(x=>x.value)),v={value,menu};if(prune)memo.set(id,v);return v
 }
 let U=(1<<M.N)-1,r=V(0,U,M.init),checks=0;
 function check(t,U,Z,menu){
  if(t===M.T)return 0;
  let ws=ix(U,M.N),G=cohort(U,Z);
  return Math.max(...menu.map(({value,plan:p},e)=>{
   A(p,"missing menu");let Z2=Array(M.N).fill(null),C=Array(M.N).fill(0),O=Array(M.N).fill(null);
   for(let i=0;i<G.length;i++)for(let w of ix(G[i],M.N)){
    let tr=p.trees[i],paid=Z[w][0]<0?0:1<<Z[w][0],l=0;
    while(!tr.commit){let j=tr.read;A(!(paid>>j&1)&&M.price[t][e][j]!==null,"read");paid|=1<<j;C[w]+=M.price[t][e][j];l+=M.lat[t][e][j];tr=tr.branches[M.W[w][j]]}
    A(l<=M.deadline[t]&&tr.f===M.F[t][e][w]&&(tr.r<0||paid>>tr.r&1),"commit");Z2[w]=[tr.r,tr.k];O[w]=tr.f;checks++;
   }
   let v=sum(ws.map(w=>C[w]*M.mass[w]));
   for(let B of group(U,M.N,w=>O[w]+(M.publicCost?":"+C[w]:""))){let z=p.children.find(x=>x.U===B);A(z,"public child");v+=check(t+1,B,Z2,z.menu)}
   A(v===value,"cost replay");return v
  }))
 }
 if(Number.isFinite(r.value))A(check(0,U,M.init,r.menu)===r.value,"root replay");
 return {value:Number.isFinite(r.value)?r.value:null,mean:Number.isFinite(r.value)?r.value/mass(U):null,menu:r.menu,states,local,global,checks}
}
function evalInformed(M,R){
 if(R.value===null)return null;
 function run(t,w,menu){if(t===M.T)return 0;return Math.max(...menu.map(({plan:p})=>p.C[w]+run(t+1,w,p.children.find(x=>x.U>>w&1).menu)))}
 let costs=M.W.map((_,w)=>run(0,w,R.menu));return {costs,weighted:sum(costs.map((v,w)=>v*M.mass[w])),worst:Math.max(...costs)}
}
let cases=0,oracleCandidates=0,strictInfo=0,publicCostImproves=0,publicCostWorsens=0,publicCostFeasibilityGaps=0,witness=null,publicWitness=null,replayChecks=0;
const W=[[0,0],[0,1],[1,0],[1,1]];
for(let t=0;t<100;t++){
 let n=3+rnd(2),w=W.slice(0,n),F=Array.from({length:2},()=>Array.from({length:2},()=>w.map(()=>rnd(2)))),price=F.map(()=>Array.from({length:2},()=>[1+rnd(4),1+rnd(4)]));
 if(t%9===0)price[1][rnd(2)][rnd(2)]=null;
 const M=make(w,F,price,{K:1,cap:t%4===0?0:1,mass:w.map(()=>1+rnd(3)),deadline:[1+rnd(2),1+rnd(2)]});
 const a=synth(M),b=synth(M,false);
 A(a.value===b.value,"unpruned policy");
 if(a.value!==null){let x=evalInformed(M,a);A(x.weighted>=a.value,"adversary monotone");if(x.weighted>a.value){strictInfo++;if(!witness)witness={M,observable:a.value,informed:x,mean:a.mean}}}
 const p=synth({...M,publicCost:true}),q=synth({...M,publicCost:true},false);A(p.value===q.value,"public price oracle");
 if(a.value!==null&&p.value!==null){publicCostImproves+=+(p.value<a.value);publicCostWorsens+=+(p.value>a.value)}
 if((a.value===null)!==(p.value===null))publicCostFeasibilityGaps++;
 if(!publicWitness&&a.value!==p.value)publicWitness={M,privateValue:a.value,publicValue:p.value};
 oracleCandidates+=b.global+q.global;replayChecks+=a.checks+p.checks;cases++
}
const loss=[[0,1],[1,0]],observable=Math.max(...[0,1].map(e=>sum(loss.map(x=>x[e]))/2)),informed=sum(loss.map(x=>Math.max(...x)))/2;
A(observable===.5&&informed===1,"information gap");
let caching=[];
for(let n=2;n<=12;n++)for(let k=1;k<n;k++){
 let e=Infinity,m=Infinity;for(let S=0;S<1<<n;S++){let p=ix(S,n);if(p.length>k)continue;let c=Array.from({length:n},(_,j)=>p.includes(j)?1:9);
 e=Math.min(e,sum(c)/n);m=Math.min(m,Math.max(...c))}
 A(Math.abs(e-(1+8*(n-k)/n))<1e-10&&m===9,"cache lower");caching.push({n,k,offline:1,onlineExpected:e,onlineAdversarial:m})
}
return {scope:"Finite two-page two-stage public adversarial request game, deterministic controller, initial distribution, exact outputs, private paid reads and at most one resident page; adversary sees declared public results (optionally price), not private memory. Robust expected optimum; informed evaluation of same compiled policy only. Publishing price changes both agents' information; no monotonicity of reoptimized value asserted. No physical measurements.",cases,oracleCandidates,replayChecks,strictInfo,publicCostImproves,publicCostWorsens,publicCostFeasibilityGaps,witness,publicWitness,lossWitness:{observable,informed},cacheCases:caching};
}
console.log(JSON.stringify(observableGame(),null,2));
