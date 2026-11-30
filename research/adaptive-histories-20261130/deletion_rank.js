/* Exact rank of normalized top-k observation menus under deletion budgets. */
function deletionRank(){
"use strict";
const A=(x,m)=>{if(!x)throw Error(m)},B=x=>BigInt(x),abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){let r=a%b;a=b;b=r}return a}
function rank(rows){
 if(!rows.length)return 0;let R=rows.map(a=>a.map(B)),n=R[0].length,k=0;
 for(let j=0;j<n&&k<R.length;j++){
  let i=R.findIndex((a,i)=>i>=k&&a[j]!==0n);if(i<0)continue;[R[k],R[i]]=[R[i],R[k]];
  for(let i=k+1;i<R.length;i++)if(R[i][j]){
   let a=R[k][j],b=R[i][j];for(let z=j;z<n;z++)R[i][z]=a*R[i][z]-b*R[k][z];
   let g=R[i].slice(j).reduce(gcd,0n);if(g>1n)for(let z=j;z<n;z++)R[i][z]/=g
  }k++
 }return k
}
function subsets(n,k){
 let a=[];function go(i,S){if(S.length===k){a.push(S);return}for(let j=i;j<=n-(k-S.length);j++)go(j+1,S.concat(j))}go(0,[]);return a
}
let base=0,signatures=0;
for(let m=2;m<=9;m++)for(let k=1;k<m;k++){
 let w=Array.from({length:m},(_,i)=>B(1+i*i)),rows=subsets(m,k).map(S=>w.map((v,j)=>S.includes(j)?v:0n));
 A(rank(rows)===m,"rank full");base++;
 // Every weighted k-subset is produced by deleting exactly m-k other
 // original records. Test rank against explicit finite marks when small.
 if(m<=6){
  const sig=new Set();
  for(let x=0;x<3**m;x++){let q=x,v=Array.from({length:m},()=>{let z=q%3;q=Math.floor(q/3);return B(z)});
   sig.add(rows.map(a=>a.reduce((s,z,i)=>s+z*v[i],0n).toString()).join(","))}
  A(sig.size===3**m,"finite mark bound");signatures+=sig.size
 }
}
let seed=0x9fe5a12b;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
let cases=0,queries=0,deletionRows=0,baseRanks=[],strict=0;
for(let t=0;t<300;t++){
 let n=3+rnd(7),k=1+rnd(n-1),b=1+rnd(n-k),Q=Array.from({length:1+rnd(5)},()=>Array.from({length:n},()=>rnd(13)-6));
 let rows=[],base=[],U=new Set();
 for(const q of Q){
  let order=q.map((v,i)=>i).sort((a,b)=>q[b]-q[a]||a-b),weight=q.map(v=>1n<<B(v+6));
  const top=order.slice(0,k+b);for(let i of top)U.add(i);
  base.push(weight.map((v,j)=>order.slice(0,k).includes(j)?v:0n));
  for(const S of subsets(k+b,k)){
   const keep=S.map(i=>top[i]),del=new Set(top.filter(i=>!keep.includes(i))),ref=order.filter(i=>!del.has(i)).slice(0,k);
   A(keep.join(",")===ref.join(","),"legal deletion realizes subset");
   rows.push(weight.map((v,j)=>keep.includes(j)?v:0n));deletionRows++
  }queries++
 }
 let r=rank(rows),r0=rank(base);A(r===U.size&&r>=r0,"union rank");strict+=+(r>r0);baseRanks.push([n,k,b,Q.length,r0,r]);cases++
}
// Explicit side-information falsifier: k=1, initial top mark x, second mark
// y, deletion command includes y as paid data. Only x must be retained for
// the restricted writer contract. General lower is for identity-only deletes.
return {scope:"Exact linear and information lower bound for normalized top-k mixtures with known fixed positive weights/order, independent hidden marks, identity-only deletions and no subsequent acquisition of original marks. B>=1 yields rank of entire top-(k+B) union across menu. Writer-supplied deleted/fresh information can change lower bound. No native model.",baseRankChecks:base,finiteSignatures:signatures,cases,queries,deletionRows,strict,example:baseRanks.find(x=>x[5]>x[4]),maxRank:Math.max(...baseRanks.map(x=>x[5]))};
}
console.log(JSON.stringify(deletionRank(),null,2));
