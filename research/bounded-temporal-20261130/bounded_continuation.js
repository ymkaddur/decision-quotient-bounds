/* Sharp bounded and difference-constrained continuation gap. */
function boundedContinuation(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},N=-Infinity;
function value(F,L){
 let v=Infinity;
 for(let f of F){let w=N;for(let a of f){let z=Infinity;for(let l of L){let u=N;for(let i=0;i<a.length;i++)u=Math.max(u,a[i]+l[i]);z=Math.min(z,u)}w=Math.max(w,z)}v=Math.min(v,w)}return v
}
function distances(D){
 let n=D.length,d=D.map((r,i)=>r.map((v,j)=>i===j?0:v));
 for(let k=0;k<n;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)d[i][j]=Math.min(d[i][j],d[i][k]+d[k][j]);
 return d
}
function upper(b,t,U,d){
 let n=U.length,u=U.map((v,i)=>Math.min(v,b[i]===N?Infinity:t-b[i]));
 let l=Array.from({length:n},(_,i)=>Math.min(...u.map((v,j)=>v+d[j][i])));
 A(l.every((v,i)=>v>=0&&v<=U[i]&&b[i]+v<=t),"feasible continuation");
 A(l.every((v,i)=>l.every((w,j)=>w<=v+d[i][j])),"difference constraint");
 return l
}
function sharp(F,G,U,D){
 let d=distances(D),best=N,witness;
 for(let g of G){
  let t=Math.max(...g.flat()),menu=g.map(b=>upper(b,t,U,d)),gap=value(F,menu)-t;
  if(gap>best){best=gap;witness={menu,t,g}}
 }
 A(value(F,witness.menu)-value(G,witness.menu)===best,"sharp separation");
 return {gap:best,...witness}
}
function enumerate(U,D){
 let out=[];function go(v){if(v.length===U.length){if(v.every((x,i)=>v.every((y,j)=>y<=x+D[i][j])))out.push(v);return}
 for(let i=0;i<=U[v.length];i++)go(v.concat(i))}
 go([]);return out
}
function exact(F,G,L){
 let best=N,menus=0;
 for(let mask=1;mask<2**L.length;mask++){
  let m=L.filter((_,i)=>mask>>i&1);
  best=Math.max(best,value(F,m)-value(G,m));menus++
 }
 return {best,menus}
}
let seed=0x638dca51;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function cell(n){let a=Array.from({length:n},()=>rnd(4)?rnd(5):N);if(a.every(v=>v===N))a[0]=0;return a}
function family(n){return Array.from({length:1+rnd(3)},()=>Array.from({length:1+rnd(3)},()=>cell(n)))}
let tests=0,enumerated=0,finiteBound=0,strictReduction=0,negative=0,zero=0,positive=0,randomMenus=0,maximalChecks=0,witness=null;
function unbounded(F,G){const d=(a,b)=>Math.max(...a.map((v,i)=>v===N?N:b[i]===N?Infinity:v-b[i]));return Math.max(...G.map(g=>Math.min(...F.map(f=>Math.max(...f.map(a=>Math.min(...g.map(b=>d(a,b)))))))))}
for(let t=0;t<280;t++){
 let n=2,U=[1+rnd(2),1+rnd(2)],D=[[0,rnd(4)],[rnd(4),0]],F=family(n),G=family(n),q=sharp(F,G,U,D),L=enumerate(U,D),r=exact(F,G,L);
 A(q.gap===r.best,"all bounded menus");enumerated+=r.menus;tests++;
 const g0=unbounded(F,G);A(q.gap<=g0,"bounded <= unrestricted");finiteBound+=+(g0===Infinity);strictReduction+=+(q.gap<g0);
 if(q.gap<0)negative++;else if(q.gap===0)zero++;else positive++;
 for(let g of G){let t0=Math.max(...g.flat());for(let b of g)for(let k=t0;k<=t0+3;k++){let l=upper(b,k,U,distances(D));for(let v of L)if(v.every((x,i)=>x+b[i]<=k)){A(v.every((x,i)=>x<=l[i]),"greatest element");maximalChecks++}}}
 if(!witness&&q.gap<g0&&Number.isFinite(g0))witness={F:F.map(f=>f.map(a=>a.map(x=>Number.isFinite(x)?x:null))),G:G.map(f=>f.map(a=>a.map(x=>Number.isFinite(x)?x:null))),U,D,gap:q.gap,unbounded:g0,menu:q.menu}
}
for(let t=0;t<400;t++){
 let n=3+rnd(4),U=Array.from({length:n},()=>1+rnd(8)),D=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0:rnd(6))),F=family(n),G=family(n),q=sharp(F,G,U,D);
 let d=distances(D);
 for(let k=0;k<12;k++){let menu=Array.from({length:1+rnd(4)},()=>{let u=U.map(v=>rnd(v+1));return u.map((_,i)=>Math.min(...u.map((v,j)=>v+d[j][i])))});
 A(value(F,menu)-value(G,menu)<=q.gap,"random menu bound");randomMenus++}
}
let F=[[[0,0]]],G=[[[0,N]]],q=sharp(F,G,[1,1],[[0,2],[2,0]]);
A(q.gap===1&&unbounded(F,G)===Infinity,"finite penalty");
return {scope:"Exact directed robust loss for bounded nonnegative continuation menus satisfying common difference constraints l_i<=l_j+D_ji, D>=0; deterministic policies and private signal cells, common admissible continuation menu. Exhaustive all nonempty integer menus for two-dimensional controls; real-valued theorem written separately. No hardware claim.",tests,enumerated,finiteBound,strictReduction,negative,zero,positive,maximalChecks,randomCases:400,randomMenus,witness,finitePenalty:{bounded:1,unrestricted:"infinity"}}
}
console.log(JSON.stringify(boundedContinuation(),null,2));
