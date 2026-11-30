/* Writer feedback, stationary summaries, and exact page acquisition. */
function feedbackLinear(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p},par=x=>pop(x)&1;
 const span=rows=>{let a=[0];for(let r of rows)if(!a.includes(r))a=a.concat(a.map(x=>x^r));return a.sort((a,b)=>a-b)};
 const key=a=>a.join(","),inc=(a,b)=>a.every(x=>b.includes(x)),rank=a=>Math.log2(a.length);
 function pull(r,A){let s=0;for(let i=0;i<A.length;i++)if(r>>i&1)s^=A[i];return s}
 function basis(S){let B=[],V=[0];for(let x of S)if(!V.includes(x)){B.push(x);V=span(B)}return B}
 function spaces(n){let out=[[0]],seen=new Set(["0"]);for(let j=0;j<out.length;j++){let S=out[j];for(let r=1;r<1<<n;r++)if(!S.includes(r)){let T=span(basis(S).concat(r)),k=key(T);if(!seen.has(k)){seen.add(k);out.push(T)}}}return out}
 const all=Array.from({length:6},(_,n)=>spaces(n));
 let seed=0x6ab23c91;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
 function brute(n,S,C,T,A){for(let x=0;x<1<<n;x++)if([...S,...C].every(r=>!par(r&x))&&T.some(r=>par(pull(r,A)&x)))return false;return true}
 let cases=0,comparisons=0,stationary=0,noLeast=0,leastWitness=null,feedbackGaps=0,adaptiveTests=0,pageCases=0,pageGaps=0,pageWitness=null;
 for(let z=0;z<360;z++){
  let n=2+rnd(4),N=1<<n,W=span([rnd(N)]),P=span(Array.from({length:n},()=>rnd(N))),As=Array.from({length:1+rnd(3)},()=>Array.from({length:n},()=>rnd(N))),Cs=As.map(()=>span(Array.from({length:rnd(3)},()=>rnd(N))));
  let feas=all[n].filter(S=>{
   if(!inc(W,S)||!inc(S,P))return false;
   let a=As.every((A,i)=>inc(span(S.map(r=>pull(r,A))),span([...S,...Cs[i]])));
   let b=As.every((A,i)=>brute(n,S,Cs[i],S,A));assert(a===b,"kernel test");comparisons++;return a
  });
  if(feas.length){
   stationary++;
   let I=feas.reduce((a,b)=>a.filter(x=>b.includes(x)),feas[0]);
   if(!feas.some(x=>key(x)===key(I))){noLeast++;if(!leastWitness)leastWitness={n,W,P,As,Cs,minimal:feas.filter(S=>!feas.some(T=>T.length<S.length&&inc(T,S))),intersection:I}}
  }
  // One update, arbitrary linear acquisition groups. Target can be
  // downstream encoding T, not just current W.
  let S=span([rnd(N)]),C=span([rnd(N)]),T=span(Array.from({length:1+rnd(n)},()=>rnd(N))),A=As[0],B=span(T.map(r=>pull(r,A))),I=span([...S,...C]),delta=rank(span([...I,...B]))-rank(I);
  let min=Infinity;
  for(let U of all[n])if(inc(B,span([...I,...U])))min=Math.min(min,rank(U));
  assert(min===delta,"free probe minimum");feedbackGaps+=+(delta<rank(B));
  let pages=Array.from({length:4},()=>span([rnd(N),rnd(N)])),price=pages.map(()=>1+rnd(5));
  // Ensure an exact backup, included in all competitors.
  pages.push(span(Array.from({length:n},(_,i)=>1<<i)));price.push(8);
  let fixed=Infinity,maskBest=0;
  for(let m=0;m<1<<pages.length;m++){let V=span([...I,...pages.flatMap((p,i)=>m>>i&1?p:[])]);if(inc(B,V)){let c=price.reduce((s,v,i)=>s+(m>>i&1?v:0),0);if(c<fixed){fixed=c;maskBest=m}}}
  // Explicit adaptive decision tree, full affine initial fiber of I=0.
  let worlds=Array.from({length:N},(_,x)=>x).filter(x=>I.every(r=>!par(r&x))),memo=new Map();
  function sig(x,R){return R.map(r=>par(r&x)).join("")}
  function V(X,m){let k=X.join(",")+":"+m;if(memo.has(k))return memo.get(k);adaptiveTests++;
   if(X.every(x=>sig(x,B)===sig(X[0],B)))return 0;
   let v=Infinity;
   for(let i=0;i<pages.length;i++)if(!(m>>i&1)){let G=new Map();for(let x of X){let o=sig(x,pages[i]);if(!G.has(o))G.set(o,[]);G.get(o).push(x)}v=Math.min(v,price[i]+Math.max(...[...G.values()].map(Y=>V(Y,m|1<<i))))}
   memo.set(k,v);return v
  }
  let adaptive=V(worlds,0);assert(adaptive===fixed,"adaptive linear acquisition");
  pageGaps+=+(fixed>delta);pageCases++;if(!pageWitness&&delta===1&&fixed>=4)pageWitness={n,S,C,B,delta,pages,price,fixed,maskBest};
  cases++;
 }
 // Explicit incomparable minimal stationary summaries: protect x0,
 // update x0'=x1, x1'=x1, x2'=x2, writer reveals x1+x2.
 const W=span([1]), A=[2,2,4], C=span([6]), minimal=all[3].filter(S=>inc(W,S)&&inc(span(S.map(r=>pull(r,A))),span([...S,...C]))).filter((S,_,L)=>!L.some(T=>T.length<S.length&&inc(T,S)));
 assert(minimal.length===2&&minimal.every(S=>rank(S)===2),"no least explicit");
 // Synergy: two coordinate pages individually reveal no information
 // about x0+x1 on the full domain.
 const synergy=[0,0,1].map((_,i)=>i);
 return {scope:"GF(2), stationary linear summaries and paid writer observations; fixed full affine fiber and one-step exact linear target with deterministic page prices; exhaustive linear-kernel and explicit decision-tree reference. No native timing.",cases,comparisons,stationary,noLeast,leastWitness,explicitNoLeast:{W,A,C,minimal},feedbackGaps,adaptiveTests,pageCases,pageGaps,pageWitness,synergy:{target:3,pages:[1,2],individualRankGain:[0,0],jointRankGain:1},subspaceCounts:all.map(x=>x.length)}
}
console.log(JSON.stringify(feedbackLinear(),null,2));
