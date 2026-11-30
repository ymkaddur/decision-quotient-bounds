/* Row-space obstruction for new-only overwrite interfaces. */
function overwriteRank(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},B=x=>BigInt(x),abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){let r=a%b;a=b;b=r}return a}
function rank(rows,n){
 let R=rows.map(a=>a.map(B)),k=0;
 for(let j=0;j<n&&k<R.length;j++){let i=R.findIndex((a,i)=>i>=k&&a[j]!==0n);if(i<0)continue;[R[k],R[i]]=[R[i],R[k]];
 for(let i=k+1;i<R.length;i++)if(R[i][j]){let a=R[k][j],b=R[i][j];for(let z=j;z<n;z++)R[i][z]=a*R[i][z]-b*R[k][z];let g=R[i].slice(j).reduce(gcd,0n);if(g>1n)for(let z=j;z<n;z++)R[i][z]/=g}k++}return k
}
let seed=0x9fe5a12b;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
let cases=0,rows=0,strict=0,finiteChecks=0,signatures=0,witness=null;
for(let t=0;t<500;t++){
 let n=2+rnd(6),g=1+rnd(n),p=1+rnd(5),groups=Array.from({length:g},()=>[]);
 for(let i=0;i<n;i++)groups[rnd(g)].push(i);
 groups=groups.filter(x=>x.length);
 const mutable=groups.filter(()=>rnd(2)),U=mutable.flat(),R=Array.from({length:p},()=>Array.from({length:n},()=>rnd(9)-4));
 let read=R.concat(mutable.flatMap(G=>R.map(r=>r.map((v,i)=>G.includes(i)?0:v))));
 let expected=mutable.reduce((s,G)=>s+rank(R.map(r=>G.map(i=>r[i])),G.length),0)+rank(R.map(r=>r.filter((_,i)=>!U.includes(i))),n-U.length),a=rank(read,n),b=rank(R,n);
 A(a===expected,"overwrite row space");
 cases++;rows+=read.length;strict+=+(a>b);
 if(!witness&&a>b)witness={R,groups,mutable,rankBefore:b,rankAfter:a};
 if(n<=5&&t<180){let f=new Set(),h=new Set();for(let x=0;x<3**n;x++){let q=x,v=Array.from({length:n},()=>{let z=q%3;q=Math.floor(q/3);return z});
  let evalr=r=>r.reduce((s,z,i)=>s+z*v[i],0),base=R.map(evalr);
  f.add(read.map(evalr).join(","));h.add(mutable.flatMap(G=>R.map(r=>r.reduce((s,z,i)=>s+(G.includes(i)?z*v[i]:0),0))).concat(base).join(","));
 }A(f.size===h.size,"finite signatures");finiteChecks++;signatures+=f.size}
}
// Exact bound for binary coordinates with fixed sum floor(n/2): all worlds
// distinguishable by initial sum and one chosen overwrite, no old receipt.
const fixed=[];for(let n=2;n<=12;n++){const k=Math.floor(n/2),S=[];for(let x=0;x<2**n;x++){let c=x.toString(2).replace(/0/g,"").length;if(c===k)S.push(x)}
 let sig=new Set(S.map(x=>Array.from({length:n},(_,i)=>k-(x>>i&1)).join(",")));
 A(sig.size===S.length,"fixed anchor");fixed.push({n,k,worlds:S.length,bits:Math.ceil(Math.log2(S.length))})
}
return {scope:"Exact row-space lower bound under blind whole-block overwrite with new values supplied, initial exact linear readers and arbitrary one-block overwrite plus subsequent exact readers, no old receipt/acquisition. Disjoint groups and fixed reader menu. Finite alphabet controls; no learned model.",cases,rows,strict,finiteChecks,signatures,witness,fixed};
}
console.log(JSON.stringify(overwriteRank(),null,2));
