/* Zero-error continuation labels, nested side information and bounded prefix capacity. */
function continuationGraph(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},pop=x=>{let n=0;for(;x;x&=x-1)n++;return n},idx=U=>Array.from({length:16},(_,i)=>i).filter(i=>U>>i&1);
let seed=0x9acd8101;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
function graph(S,Y){const n=S[0].length,g=Array(n).fill(0);for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(S.some((s,t)=>s[a]===s[b]&&Y[t][a]!==Y[t][b])){g[a]|=1<<b;g[b]|=1<<a}return g}
function proper(g,c,cap=g.length){const ct=new Map();for(let i=0;i<g.length;i++){ct.set(c[i],(ct.get(c[i])||0)+1);if(ct.get(c[i])>cap)return false;for(let j=0;j<i;j++)if(g[i]>>j&1&&c[i]===c[j])return false}return true}
function groups(U,f){const m=new Map();for(const x of idx(U)){let k=f[x];m.set(k,(m.get(k)||0)|(1<<x))}return [...m.values()]}
function exact(g,cap=g.length){
 const all=(1<<g.length)-1,ind=Array(1<<g.length).fill(false);ind[0]=true;
 for(let U=1;U<=all;U++){const x=U&-U;ind[U]=ind[U^x]&&!(g[31-Math.clz32(x)]&(U^x))}
 const memo=new Map([[0,0]]),ch=new Map();
 function V(U){if(memo.has(U))return memo.get(U);let b=Infinity,t=0,x=U&-U;for(let S=U;S;S=(S-1)&U)if(S&x&&ind[S]&&pop(S)<=cap){let v=1+V(U^S);if(v<b){b=v;t=S}}memo.set(U,b);ch.set(U,t);return b}
 const k=V(all),c=Array(g.length).fill(-1);let U=all,i=0;while(U){const S=ch.get(U);for(const x of idx(S))c[x]=i;U^=S;i++}A(i===k&&proper(g,c,cap),"color witness");return {k,c}
}
function brute(g,cap=g.length){let best=g.length,leaves=0;const c=[],ct=[];
 function go(i,k){if(i===g.length){best=Math.min(best,k);leaves++;return}for(let j=0;j<=k;j++){
  if(j===k&&k+1>best||ct[j]>=cap||c.some((v,x)=>v===j&&(g[i]>>x&1)))continue;
  c.push(j);ct[j]=(ct[j]||0)+1;go(i+1,Math.max(k,j+1));ct[j]--;c.pop()
 }}go(0,0);return {k:best,leaves}}
function nested(S,Y){
 const n=S[0].length,c=Array(n).fill(-1);
 function V(U,t,start){
  if(t===S.length){for(const x of idx(U))c[x]=start;return 1}
  let largest=0;
  for(const obs of groups(U,S[t])){
   let used=0;for(const out of groups(obs,Y[t]))used+=V(out,t+1,start+used);
   largest=Math.max(largest,used)
  }return largest;
 }
 const k=V((1<<n)-1,0,0);A(proper(graph(S,Y),c),"nested witness");return {k,c}
}
function graphToObs(g){const S=[],Y=[];for(let a=0;a<g.length;a++)for(let b=a+1;b<g.length;b++)if(g[a]>>b&1){
 S.push(g.map((_,x)=>x===b?a:x));Y.push(g.map((_,x)=>+(x===b)));
 }if(!S.length){S.push(g.map((_,x)=>x));Y.push(g.map(()=>0))}return {S,Y}}
function verifyDecode(S,Y,c){for(let t=0;t<S.length;t++){let d=new Map();for(let w=0;w<c.length;w++){const k=c[w]+":"+S[t][w];if(d.has(k)&&d.get(k)!==Y[t][w])return false;d.set(k,Y[t][w])}}return true}
let graphCases=0,boundedCases=0,partitions=0,capacityGaps=0;
for(let mask=0;mask<1024;mask++){
 const g=Array(5).fill(0);let q=0;for(let a=0;a<5;a++)for(let b=a+1;b<5;b++,q++)if(mask>>q&1){g[a]|=1<<b;g[b]|=1<<a}
 const {S,Y}=graphToObs(g);A(JSON.stringify(graph(S,Y))===JSON.stringify(g),"realize graph");
 const z=exact(g);A(verifyDecode(S,Y,z.c),"decode");
 const b=brute(g);A(z.k===b.k,"color brute");partitions+=b.leaves;graphCases++;
 for(const cap of [2,3]){const e=exact(g,cap),b=brute(g,cap);A(e.k===b.k,"capacity brute");partitions+=b.leaves;boundedCases++;capacityGaps+=+(e.k>z.k)}
}
let nestedCases=0,nonNestedSeparations=0,earlierSideInfo=0;
for(let t=0;t<400;t++){
 const n=2+rnd(7),h=1+rnd(5),S=[],Y=[];
 for(let i=0;i<h;i++){
  const prev=i?S[i-1]:Array(n).fill(0),mp=new Map();
  S.push(prev.map(v=>{const k=v+":"+rnd(3);if(!mp.has(k))mp.set(k,mp.size);return mp.get(k)}));
  Y.push(Array.from({length:n},()=>rnd(3)));
 }
 const e=exact(graph(S,Y)),z=nested(S,Y);A(e.k===z.k&&verifyDecode(S,Y,z.c),"nested formula");nestedCases++;
 // Fixed injective prefix extension (holes allowed) with capacity 2^(D-d).
 const D=Math.ceil(Math.log2(n));let d=0;while(exact(graph(S,Y),2**(D-d)).k>2**d)d++;
 const z2=exact(graph(S,Y),2**(D-d));A(z2.k<=2**d,"cap prefix");
 if(d>Math.ceil(Math.log2(e.k)))earlierSideInfo++;
 // break nesting and test naive recurrence can fail
 const T=S.map(s=>s.slice());if(h>1){T[h-1]=Array.from({length:n},()=>rnd(3));let ok=true,k;try{k=nested(T,Y).k}catch(e){ok=false}if(!ok||k!==exact(graph(T,Y)).k)nonNestedSeparations++}
}
const cycle=[18,5,10,20,9],star=[14,1,1,1];
const C=graphToObs(cycle),c=exact(cycle),s=exact(star),b=exact(star,2);
A(c.k===3&&s.k===2&&b.k===3,"witness");
// Encoder restricted to acquired producer labels. Quotient edges or loop impossibility.
function quotient(g,p){const q=Array(1+Math.max(...p)).fill(0);for(let a=0;a<g.length;a++)for(let b=a+1;b<g.length;b++)if(g[a]>>b&1){if(p[a]===p[b])return null;q[p[a]]|=1<<p[b];q[p[b]]|=1<<p[a]}return q}
let producerChecks=0,infeasible=0;
for(let t=0;t<200;t++){const n=4,g=Array(n).fill(0);for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(rnd(2)){g[a]|=1<<b;g[b]|=1<<a}
 const p=Array.from({length:n},()=>rnd(3));const q=quotient(g,p);let best=Infinity;
 for(let i=0;i<27;i++){const c=[i%3,Math.floor(i/3)%3,Math.floor(i/9)];const z=p.map(v=>c[v]);if(proper(g,z))best=Math.min(best,new Set(z).size)}
 if(!q){A(best===Infinity,"producer loop");infeasible++}else{
 // ignore unused producer classes; remove them before solving.
 const used=[...new Set(p)],qq=used.map(x=>used.reduce((s,y,j)=>s|((q[x]>>y&1)<<j),0));A(exact(qq).k===best,"producer quotient");
 }producerChecks++
}
return {scope:"Finite zero-error fixed memory symbol, free side info declared per future request, no writes to memory; nested cumulative side info special case; exact coloring and capacitated prefix extension. Not a physical memory allocation optimum.",graphCases,boundedCases,partitions,capacityGaps,nestedCases,nonNestedSeparations,earlierSideInfo,producerChecks,infeasible,oddCycle:{adjacency:cycle,sideInfo:C.S,outputs:C.Y,colors:c.c,chromatic:3,maxLocalFiberOutcomes:2},balancedPrefix:{adjacency:star,chromatic:s.k,cap2:b.k,D:2,minimumDepth:2}};
}
console.log(JSON.stringify(continuationGraph(),null,2));
