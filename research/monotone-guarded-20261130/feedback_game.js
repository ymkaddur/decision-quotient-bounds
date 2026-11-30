/* Exact small adaptive feedback game. */
function smallGame(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},X=[0,1,2,3],bit=(x,j)=>(x>>j)&1,par=x=>bit(x,0)^bit(x,1),pop=m=>m.toString(2).replace(/0/g,"").length;
const group=(U,f)=>{let g=new Map();for(let x of U){let z=f(x);if(!g.has(z))g.set(z,[]);g.get(z).push(x)}return [...g.values()]};
const output=(t,y,x)=>t===0?par(x):y?(bit(x,0)|bit(x,1)):(bit(x,0)&bit(x,1));
function run(layout,prices,receipt,B,mode){
 const pages=layout==="columns"?[[0],[1]]:[[0,1]],n=pages.length,need=(1<<n)-1;
 const obs=(p,x)=>pages[p].reduce((z,j,k)=>z+(bit(x,j)<<k),0),cost=m=>prices.reduce((s,v,i)=>s+(m>>i&1?v:0),0);
 let nodes=0,trans=0,kept=0,discarded=0,mem=new Map(),prMemo=new Map();
 function actions(U,m,f,b){
  const out=[];
  for(let p=0;p<n;p++)if(!(m>>p&1)&&b>=1)out.push({G:group(U,x=>obs(p,x)),m:m|1<<p,f,b:b-1,c:prices[p]});
  if(!f&&receipt!==false){
   let a=need&~m,k=receipt===null?pop(a):1,c=receipt===null?cost(a):receipt;
   if(k<=b&&(receipt!==null||a!==0))out.push({G:group(U,x=>receipt===null?pages.map((_,p)=>a>>p&1?obs(p,x):-1).join(","):par(x)),m:receipt===null?m|a:m,f:true,b:b-k,c})
  }
  return out
 }
 function commit(t,y,U,m,f,b){
  let z=output(t,y,U[0]);if(U.some(x=>output(t,y,x)!==z))return null;
  let k=[U.join(","),m,+f,z].join("|");return {U,m,f,b,y:z,c:0,k}
 }
 function dom(g,h){return g.every(x=>h.some(y=>x.k===y.k&&y.b<=x.b&&y.c>=x.c))}
 function compile(U,m,f,b){
  let key=[U.join(","),m,+f,b].join(";");if(prMemo.has(key))return prMemo.get(key);
  let F=[];function add(g){if(F.some(h=>dom(h,g))){discarded++;return}F=F.filter(h=>!dom(g,h));F.push(g)}
  let d=commit(0,0,U,m,f,b);if(d)add([d]);
  for(let a of actions(U,m,f,b)){
   let G=a.G.map(V=>compile(V,a.m,a.f,a.b));if(G.some(z=>!z.length))continue;
   function go(i,g){if(i===G.length){add(g.map(x=>({...x,c:x.c+a.c})));return}for(let p of G[i])go(i+1,g.concat(p))}
   go(0,[]);
  }
  kept+=F.length;prMemo.set(key,F);return F
 }
 function V(t,y,U,m,f,b){
  if(t===2)return 0;let key=[t,y,U.join(","),m,+f,b].join(";");if(mem.has(key))return mem.get(key);nodes++;
  let v=Infinity;
  if(mode==="profile"&&t===0){
   for(let p of compile(U,m,f,b)){let z=Math.max(...p.map(d=>d.c+V(1,d.y,d.U,d.m,d.f,d.b)));v=Math.min(v,z);trans++}
  }else{
   let d=commit(t,y,U,m,f,b);if(d)v=Math.min(v,V(t+1,d.y,d.U,d.m,d.f,d.b));
   for(let a of actions(U,m,f,b)){let z=a.c+Math.max(...a.G.map(U=>V(t,y,U,a.m,a.f,a.b)));v=Math.min(v,z);trans++}
  }
  mem.set(key,v);return v
 }
 let v=V(0,0,X,0,false,B);return {value:Number.isFinite(v)?v:null,nodes,trans,kept,discarded}
}
let cases=[],checks=0,wins=0,generatedTies=0;
for(let layout of ["columns","compact"])for(let B of [1,2,3])for(let prices of layout==="columns"?[[1,1],[3,1]]:[[1],[3]]){
 let arms=[];for(let receipt of [false,null,0,3]){let a=run(layout,prices,receipt,B,"profile"),b=run(layout,prices,receipt,B,"direct");A(a.value===b.value,"direct/profile");arms.push({receipt,a,b});checks++}
 A(arms[0].a.value===arms[1].a.value,"generated receipt never beats raw with full pages shared");generatedTies++;if(arms[0].a.value!==null&&arms[2].a.value!==null&&arms[2].a.value<arms[0].a.value)wins++;cases.push({layout,B,prices,arms})
}
return {scope:"Two adaptive Boolean consumers: parity then OR/AND by prior parity. Explicit paid page observations, shared acquisition credit, full recorded public history, no eviction, all acquired information retained. Generated parity reads and reuses actual backing pages; independent supplied receipt has declared price and one credit. Exact local profiles vs direct micro-action recursion with memoization. Synthetic, no hardware measurements.",checks,generatedTies,wins,cases}
}
console.log(JSON.stringify(smallGame(),null,2));
