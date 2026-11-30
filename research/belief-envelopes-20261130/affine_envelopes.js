/* Exact backward directional envelopes for affine resource updates. */
function affineEnvelopes(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},dot=(a,b)=>a[0]*b[0]+a[1]*b[1],mv=(a,x)=>a.map(r=>dot(r,x)),pull=(a,d)=>[a[0][0]*d[0]+a[1][0]*d[1],a[0][1]*d[0]+a[1][1]*d[1]],key=d=>d.join(",");
let seed=0x9fe5a12b;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const mats=[[[1,0],[0,1]],[[0,0],[0,1]],[[1,0],[0,0]],[[0,1],[1,0]],[[1,1],[0,1]],[[1,0],[1,1]]],D=2,B=2;
function directions(M){
 const S=Array.from({length:M.T+1},()=>Array.from({length:M.n},()=>new Map()));
 for(let t=M.T;t>=0;t--)for(let x=0;x<M.n;x++){
  const m=S[t][x];for(const c of M.caps[t])m.set(key(c.d),c.d);
  if(t===M.T)m.set(key(M.obj),M.obj);
  else for(let e=0;e<M.E;e++)for(let a=0;a<M.R;a++)for(let z of M.trans[t][e][a][x])for(let d of S[t+1][z.y].values()){
   let p=pull(z.A,d);m.set(key(p),p)
  }
 }return S.map(a=>a.map(m=>[...m.values()].sort((a,b)=>key(a).localeCompare(key(b)))))
}
function model(){
 const n=2+rnd(2),T=3,E=2,R=2,init=Array.from({length:n},()=>1+rnd(3)),obj=[1,1];
 const caps=Array.from({length:T+1},(_,t)=>t===0?[]:[{d:[1,0],cap:2+t*3+rnd(4)},{d:[0,1],cap:2+t*3+rnd(4)},...(t%2?[{d:[1,1],cap:4+t*4+rnd(7)}]:[])]);
 const out=Array.from({length:T},()=>Array.from({length:E},()=>Array.from({length:n},()=>rnd(2))));
 const trans=Array.from({length:T},(_,t)=>Array.from({length:E},(_,e)=>Array.from({length:R},(_,a)=>Array.from({length:n},(_,x)=>Array.from({length:B},()=>({y:rnd(n),o:a===1?x:rnd(2),A:mats[rnd(mats.length)],b:[rnd(3),rnd(3)],legal:a===1||rnd(10)!==0,lat:1+rnd(2)}))))));
 return {n,T,E,R,init,obj,caps,out,trans,dead:[2,2,2]}
}
function oracle(M,compressed=true){
 const DS=directions(M),idx=DS.map(a=>a.map(v=>new Map(v.map((d,i)=>[key(d),i]))));
 let nodes=0,paths=0,memo=new Map(),hits=0,checks=0,maxD=Math.max(...DS.flat().map(x=>x.length));
 function fresh(t){return Array.from({length:M.n},(_,x)=>({m:0,mom:[0,0],h:DS[t][x].map(()=>null)}))}
 function offer(S,t,x,m,mom,h){
  let s=S[x];s.m+=m;s.mom=s.mom.map((v,j)=>v+mom[j]);s.h=s.h.map((v,j)=>v===null?h[j]:Math.max(v,h[j]))
 }
 function project(t,P){let S=fresh(t);for(let p of P)offer(S,t,p.x,p.m,p.r.map(x=>x*p.m),DS[t][p.x].map(d=>dot(d,p.r)));return S}
 function V(t,S){
  let P=compressed?S:null;
  if(compressed){for(let x=0;x<M.n;x++)if(P[x].m)for(let d of M.caps[t])if(P[x].h[idx[t][x].get(key(d.d))]>d.cap)return {e:Infinity,w:Infinity}}
  else if(S.some(p=>M.caps[t].some(d=>dot(d.d,p.r)>d.cap)))return {e:Infinity,w:Infinity};
  let k=compressed?t+":"+JSON.stringify(P):"";if(compressed&&memo.has(k)){hits++;return memo.get(k)}nodes++;
  if(t===M.T){if(!compressed)return {e:S.reduce((s,p)=>s+p.m*dot(M.obj,p.r),0),w:Math.max(...S.map(p=>dot(M.obj,p.r)))};
   return {e:P.reduce((s,p)=>s+dot(M.obj,p.mom),0),w:Math.max(...P.map((p,x)=>p.m?p.h[idx[t][x].get(key(M.obj))]:-Infinity))}}
  let e=-Infinity,w=-Infinity;
  for(let q=0;q<M.E;q++){
   let be=Infinity,bw=Infinity;
   for(let a=0;a<M.R;a++){
    let G=new Map(),ok=true;
    function put(x,z,cb){
     if(!z.legal||z.lat>M.dead[t])return false;
     if(!G.has(z.o))G.set(z.o,{out:M.out[t][q][x],s:compressed?fresh(t+1):[]});
     let g=G.get(z.o);if(g.out!==M.out[t][q][x])return false;cb(g.s);paths++;return true
    }
    if(compressed){
     outer:for(let x=0;x<M.n;x++)if(P[x].m)for(let z of M.trans[t][q][a][x]){
      let p=P[x],mom=mv(z.A,p.mom).map((v,j)=>v+p.m*z.b[j]),h=DS[t+1][z.y].map(d=>{
       let i=idx[t][x].get(key(pull(z.A,d)));A(i!==undefined&&p.h[i]!==null,"closed direction");checks++;return p.h[i]+dot(d,z.b)
      });
      if(!put(x,z,s=>offer(s,t+1,z.y,p.m,mom,h))){ok=false;break outer}
     }
    }else{
     outer:for(let p of S)for(let z of M.trans[t][q][a][p.x]){
      let r=mv(z.A,p.r).map((v,j)=>v+z.b[j]);
      if(!put(p.x,z,s=>s.push({x:z.y,m:p.m,r}))){ok=false;break outer}
     }
    }
    if(!ok)continue;let v=0,u=-Infinity;
    for(let {s} of G.values()){let r=V(t+1,s);v+=r.e;u=Math.max(u,r.w)}
    be=Math.min(be,v);bw=Math.min(bw,u)
   }
   e=Math.max(e,be);w=Math.max(w,bw)
  }
  let r={e,w};if(compressed)memo.set(k,r);return r
 }
 const P=M.init.map((m,x)=>({m,x,r:[0,0]})),r=V(0,compressed?project(0,P):P);
 return {expectedNumerator:Number.isFinite(r.e)?r.e:null,worst:Number.isFinite(r.w)?r.w:null,denominator:M.init.reduce((s,v)=>s+v,0)*B**M.T,nodes,paths,hits,maxD,checks,directionCounts:DS.map(a=>a.map(x=>x.length))}
}
let cases=0,valid=0,nodes=0,fullNodes=0,paths=0,fullPaths=0,checks=0,maxDirections=0,memoHits=0,witness=null;
for(let t=0;t<220;t++){
 let M=model(),a=oracle(M),b=oracle(M,false);
 A(a.expectedNumerator===b.expectedNumerator&&a.worst===b.worst,"affine full-path mismatch");cases++;valid+=+(a.worst!==null);nodes+=a.nodes;fullNodes+=b.nodes;paths+=a.paths;fullPaths+=b.paths;checks+=a.checks;maxDirections=Math.max(maxDirections,a.maxD);memoHits+=a.hits;
 if(!witness&&a.worst!==null&&a.maxD>4)witness={M,a,b}
}
// Exact pullback falsifier: distinct distributions of spent resources with
// identical coordinate maxima and mean, merge into same world, shear then cap.
const P=[[1,0],[0,1]],Q=[[1,1],[0,0]],T=[[1,1],[0,0]],h=S=>Math.max(...S.map(x=>mv(T,x)[0]));
A(h(P)===1&&h(Q)===2,"shear gap");
// Unbounded direction closure under a repeated shear, primitive slopes 0..n.
const closure=Array.from({length:17},(_,i)=>[1,i]);
const signed={P:[0,2],Q:[1,1,1,2],note:'same upper alone cannot evaluate reflected maximum; lower support also required',reflection:[Math.max(0,-2),Math.max(-1,-1,-1,-2)]};
return {scope:"Affine resource updates (reset/swap/transfer), exact finite backward pullback directions per stage/world, weighted moments for expected terminal objective, support envelopes for worst terminal objective and pathwise hard caps, same public adaptive requests. Full transcript oracle. No finite-tag or physical claims.",cases,valid,nodes,fullNodes,paths,fullPaths,checks,maxDirections,memoHits,witness,affineFalsifier:{P,Q,T,maxAfter:[h(P),h(Q)],sameMean:[0.5,0.5]},unboundedClosureExample:closure,signedDirectionFalsifier:signed};
}
console.log(JSON.stringify(affineEnvelopes(),null,2));
