const fs=require('fs'),path=require('path');
const I=process.env.MAKEFUN_INPUT_DIR||'/input',O=process.env.MAKEFUN_OUTPUT_DIR||'/output';
function parse(t){const L=t.trim().split('\n'),a=L[0].split(' ').map(Number);
const c=l=>l.trim()==='0'?[]:l.trim().split(' ').map(Number);
return{W:a[0],H:a[1],R:L.slice(1,1+a[1]).map(c),C:L.slice(1+a[1],1+a[1]+a[0]).map(c)};}
let F,B,EB,FB,DF,CE,KN,OT,MK,work=0,cap=0;
function lineSolve(kn,cl){
 const n=kn.length,k=cl.length,W=n+1,W2=n+2;
 work++;
 EB[0]=0;FB[0]=0;
 for(let i=0;i<n;i++){EB[i+1]=EB[i]+(kn[i]===0?1:0);FB[i+1]=FB[i]+(kn[i]===1?1:0);}
 const noE=(a,b)=>EB[b]-EB[a]===0,noF=(a,b)=>FB[b]-FB[a]===0;
 for(let i=0;i<=n;i++)F[i]=noF(0,i)?1:0;
 for(let j=1;j<=k;j++){
  const len=cl[j-1],r=j*W,p=(j-1)*W;
  for(let i=0;i<=n;i++){
   let ok=0;
   if(i>0&&F[r+i-1]&&kn[i-1]!==1)ok=1;
   else{const s=i-len;
    if(s>=0&&noE(s,i)){
     if(j===1)ok=F[s];
     else ok=s>0&&kn[s-1]!==1&&F[p+s-1]?1:0;}}
   F[r+i]=ok;}}
 if(!F[k*W+n])return null;
 for(let i=0;i<=n;i++)B[k*W2+i]=noF(i,n)?1:0;
 for(let j=0;j<k;j++)B[j*W2+n]=0;
 for(let j=k-1;j>=0;j--){
  const len=cl[j],r=j*W2,nx=(j+1)*W2;
  for(let i=n-1;i>=0;i--){
   let ok=0;
   if(kn[i]!==1&&B[r+i+1])ok=1;
   else{const e=i+len;
    if(e<=n&&noE(i,e)){
     if(j===k-1)ok=B[k*W2+e];
     else ok=e<n&&kn[e]!==1&&B[nx+e+1]?1:0;}}
   B[r+i]=ok;}}
 for(let c=0;c<n;c++){let e=0;
  if(kn[c]!==1)for(let j=0;j<=k;j++)if(F[j*W+c]&&B[j*W2+c+1]){e=1;break;}
  CE[c]=e;}
 for(let i=0;i<=n;i++)DF[i]=0;
 for(let j=0;j<k;j++){
  const len=cl[j];
  for(let s=0;s+len<=n;s++){
   if(!noE(s,s+len))continue;
   let left;
   if(j===0)left=F[s];
   else left=s>0&&kn[s-1]!==1&&F[j*W+s-1]?1:0;
   if(!left)continue;
   const e=s+len;
   let right;
   if(j===k-1)right=B[k*W2+e];
   else right=e<n&&kn[e]!==1&&B[(j+1)*W2+e+1]?1:0;
   if(right){DF[s]++;DF[e]--;}}}
 let run=0;
 for(let i=0;i<n;i++){
  run+=DF[i];
  const f=run>0,e=CE[i];
  if(!f&&!e)return null;
  OT[i]=f&&e?-1:f?1:0;}
 return OT;}
function propagate(g,W,H,R,C,seeds){
 const q=[],inQ=new Uint8Array(H+W);
 for(const i of seeds){q.push(i);inQ[i]=1;}
 for(let h=0;h<q.length;h++){
  const id=q[h];inQ[id]=0;
  const isRow=id<H,idx=isRow?id:id-H,n=isRow?W:H,cl=isRow?R[idx]:C[idx];
  for(let i=0;i<n;i++)KN[i]=isRow?g[idx*W+i]:g[i*W+idx];
  const r=lineSolve(KN.subarray(0,n),cl);
  if(!r)return 0;
  for(let i=0;i<n;i++)if(r[i]!==-1&&KN[i]===-1){
   const x=isRow?i:idx,y=isRow?idx:i;
   g[y*W+x]=r[i];
   const o=isRow?H+x:y;
   if(!inQ[o]){q.push(o);inQ[o]=1;}}}
 return 1;}
function solved(g){for(let i=0;i<g.length;i++)if(g[i]===-1)return 0;return 1;}
function probe(g,W,H,R,C){
 const N=W*H;
 for(let moved=1;moved;){
  moved=0;
  for(let c=0;c<N;c++){
   if(g[c]!==-1)continue;
   const x=c%W,y=(c/W)|0;
   const g2=g.slice();g2[c]=1;
   const s1=propagate(g2,W,H,R,C,[y,H+x]);
   if(s1&&solved(g2)){g.set(g2);return 1;}
   const g3=g.slice();g3[c]=0;
   const s2=propagate(g3,W,H,R,C,[y,H+x]);
   if(s2&&solved(g3)){g.set(g3);return 1;}
   if(!s1&&!s2)return -1;
   if(!s1){g.set(g3);moved=1;continue;}
   if(!s2){g.set(g2);moved=1;continue;}
   let ch=0;const sd=[];MK.fill(0);
   for(let i=0;i<N;i++)if(g[i]===-1&&g2[i]!==-1&&g2[i]===g3[i]){
    g[i]=g2[i];ch=1;
    const yy=(i/W)|0,xx=i%W;
    if(!MK[yy]){MK[yy]=1;sd.push(yy);}
    if(!MK[H+xx]){MK[H+xx]=1;sd.push(H+xx);}}
   if(ch){
    if(!propagate(g,W,H,R,C,sd))return -1;
    if(solved(g))return 1;
    moved=1;}}}
 return 0;}
function pickCell(g,W,H){
 let best=1e9,bx=0,by=0;
 for(let y=0;y<H;y++){let c=0,fx=-1;
  for(let x=0;x<W;x++)if(g[y*W+x]===-1){c++;if(fx<0)fx=x;}
  if(c&&c<best){best=c;bx=fx;by=y;}}
 for(let x=0;x<W;x++){let c=0,fy=-1;
  for(let y=0;y<H;y++)if(g[y*W+x]===-1){c++;if(fy<0)fy=y;}
  if(c&&c<best){best=c;bx=x;by=fy;}}
 return best===1e9?null:[bx,by];}
function dfs(g,W,H,R,C,seeds){
 if(!propagate(g,W,H,R,C,seeds))return null;
 if(solved(g))return g;
 if(work>cap)return undefined;
 const pr=probe(g,W,H,R,C);
 if(pr===1)return g;
 if(pr===-1)return null;
 if(work>cap)return undefined;
 const cell=pickCell(g,W,H);
 if(!cell)return g;
 const[bx,by]=cell;
 for(const v of[1,0]){
  const g2=g.slice();g2[by*W+bx]=v;
  const r=dfs(g2,W,H,R,C,[by,H+bx]);
  if(r)return r;
  if(r===undefined)return undefined;}
 return null;}
function solvePuzzle(p,cp){
 const{W,H}=p,g=new Int8Array(W*H).fill(-1);
 const maxN=Math.max(W,H);
 let maxK=0;
 for(const cl of[...p.R,...p.C])if(cl.length>maxK)maxK=cl.length;
 F=new Uint8Array((maxK+1)*(maxN+1));
 B=new Uint8Array((maxK+1)*(maxN+2));
 EB=new Int16Array(maxN+1);FB=new Int16Array(maxN+1);
 DF=new Int16Array(maxN+1);CE=new Uint8Array(maxN);
 KN=new Int8Array(maxN);OT=new Int8Array(maxN);MK=new Uint8Array(W+H);
 work=0;cap=cp;
 const all=[];for(let i=0;i<W+H;i++)all.push(i);
 const r=dfs(g,W,H,p.R,p.C,all);
 return r||g;}
const ids=fs.readdirSync(I).sort();
const jobs=ids.map(id=>({id,p:parse(fs.readFileSync(path.join(I,id,'puzzle.txt'),'utf8'))}));
jobs.sort((a,b)=>a.p.W*a.p.H-b.p.W*b.p.H);
for(const{id,p}of jobs){
 const cells=p.W*p.H;
 const cp=cells<=700?40000:cells<=2500?150000:80000;
 const g=solvePuzzle(p,cp);
 const lines=[];
 for(let y=0;y<p.H;y++){let s='';
  for(let x=0;x<p.W;x++)s+=g[y*p.W+x]===1?'#':'.';
  lines.push(s);}
 fs.mkdirSync(path.join(O,id),{recursive:true});
 fs.writeFileSync(path.join(O,id,'solution.txt'),lines.join('\n')+'\n');}
