// Erdos #883 -- independent second implementation (C translation of indep.py, written separately
// from v2/v3/v4/verify883.c).  It enumerates the family F_n top-down, the opposite direction:
//   A is built from the largest (omega(rad), value) elements down to 1, as an up-set for
//   w < v  <=>  rad(w) | rad(v) and (rad(w) != rad(v) or w < v).
// Constraints applied during the search (each is a consequence of Lemma 2 in WRITEUP.md):
//   - up-set; 1 not in A; primes > n/2 not in A;
//   - prime rule: prime p in A with j = n/p >= 2, P_j = prod of primes <= j, P_j <= n, P_j != p
//     (and tier(p) = 0 if j = 2)  =>  P_j in A;
//   - early local-maximality test for pairs (w certainly in A, v certainly in O), against the upper
//     bound "everything not yet put in O" (valid because the condition is monotone).
// Checked from scratch at each leaf: lexicographic canonicity of the big-prime patterns (Lemma 3),
// full local maximality (Lemma 2(3)), then a k-cycle for every odd 3 <= k <= n/3+1.
// The cycle search orders start vertices by decreasing degree and tries neighbours from the
// highest-numbered one down (v4 tries lowest first).
// Usage: ./indep n   (25 <= n <= 127)
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 bs;
#define B(m) (((bs)1) << (m))           /* bit m, m = 1..127 */
static int n, f, sz, kmax;
static int R[130], W[130], tierv[130], gv[130], bigp[130];
static long phi[130];
static bs nbr[130], succ[130];
static int ord[130];
static int prmrule[130];   /* for prime p: element that must be in A if p is in A (0 = none) */
static int need2out[130];  /* primes p (j=2, tier 0) that force 2 in A */
static int isprime(int p){ if(p<2) return 0; for(int q=2;q*q<=p;q++) if(p%q==0) return 0; return 1; }
static int gcdi(int a,int b){ while(b){ int t=a%b; a=b; b=t; } return a; }
static int pc(bs x){ return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64)); }
static int hib(bs x){ unsigned long long hi=(unsigned long long)(x>>64); if(hi) return 127-__builtin_clzll(hi); return 63-__builtin_clzll((unsigned long long)x); }
/* classes of big primes */
static int ncl, clk[130], cln[130], clp[130][40], upos[130][40], nup[130];
static long long sets=0, fails=0, pruned=0;
/* ---------- cycle search ---------- */
static bs CA; static int Ks, s0; static bs allow;
static int dfs(int cur,int len,bs used){
  if(len==Ks) return (int)((nbr[cur]>>s0)&1);
  bs c=nbr[cur]&allow&~used; if(len==Ks-1) c&=nbr[s0];
  while(c){ int b=hib(c); c&=~B(b); if(dfs(b,len+1,used|B(b))) return 1; }
  return 0; }
static int has_cycle(bs A,int k){
  int vs[130],m=0,dg[130];
  for(int v=1;v<=n;v++) if((A>>v)&1){ vs[m++]=v; dg[v]=pc(nbr[v]&A); }
  for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) if(dg[vs[j]]>dg[vs[i]]){ int t=vs[i]; vs[i]=vs[j]; vs[j]=t; }
  bs ex=0; Ks=k; CA=A;
  for(int i=0;i<m;i++){ s0=vs[i]; allow=A&~ex&~B(s0); ex|=B(s0); if(dfs(s0,1,B(s0))) return 1; }
  return 0; }
/* ---------- leaf checks ---------- */
static int canonical(bs A){
  for(int c=0;c<ncl;c++) for(int i=0;i+1<cln[c];i++){
    int P=clp[c][i], Q=clp[c][i+1];
    for(int t=0;t<nup[c];t++){ int u=upos[c][t]; int a=!((A>>(P*u))&1), b=!((A>>(Q*u))&1);
      if(a!=b){ if(a<b) return 0; break; } } }
  return 1; }
static int locmax(bs A){
  for(int v=1;v<=n;v++) if(!((A>>v)&1)) for(int w=1;w<=n;w++) if(((A>>w)&1) && phi[v]>phi[w])
    if((nbr[v]&A&~B(w)&~nbr[w])==0) return 0;
  return 1; }
static void leaf(bs A){
  if(!canonical(A) || !locmax(A)) return;
  sets++;
  for(int k=3;k<=kmax;k+=2) if(!has_cycle(A,k)){ fails++; printf("FAIL k=%d\n",k); }
}
/* partial lexicographic test: compare patterns on the decided prefix (in significance order) */
static int canon_prefix_ok(bs A,bs O){
  for(int c=0;c<ncl;c++) for(int i=0;i+1<cln[c];i++){
    int P=clp[c][i], Q=clp[c][i+1];
    for(int t=0;t<nup[c];t++){ int u=upos[c][t];
      int dP=((A|O)>>(P*u))&1, dQ=((A|O)>>(Q*u))&1; if(!dP||!dQ) break;
      int a=(O>>(P*u))&1, b=(O>>(Q*u))&1;
      if(a!=b){ if(a<b) return 0; break; } } }
  return 1; }
/* ---------- enumeration ---------- */
static void rec(int i,bs A,bs O,int cnt){
  if(cnt==sz){ leaf(A); return; }
  if(i==n) return;
  if(n-i < sz-cnt) return;
  int v=ord[i];
  /* v into A */
  int okA=1;
  if((succ[v]&A)!=succ[v]) okA=0;                 /* successors are decided earlier */
  if(okA && v==1) okA=0;
  if(okA && isprime(v) && 2*v>n) okA=0;
  if(okA && prmrule[v] && prmrule[v]!=2 && !((A>>prmrule[v])&1)) okA=0;
  if(okA){ bs Aub=~O; /* early local-max: v (certain A) vs u (certain O) */
    for(int u=1;u<=n && okA;u++) if(((O>>u)&1) && phi[u]>phi[v] && (nbr[u]&Aub&~B(v)&~nbr[v])==0) okA=0;
    if(okA && bigp[v] && !canon_prefix_ok(A|B(v),O)) okA=0;
    if(!okA) pruned++; else rec(i+1,A|B(v),O,cnt+1); }
  /* v into O */
  int okO=1;
  if(v==2) for(int p=3;p<=n;p++) if(need2out[p] && ((A>>p)&1)) okO=0;
  if(okO){ bs O2=O|B(v), Aub=~O2;
    for(int w=1;w<=n && okO;w++) if(((A>>w)&1) && phi[v]>phi[w] && (nbr[v]&Aub&~B(w)&~nbr[w])==0) okO=0;
    if(okO && bigp[v] && !canon_prefix_ok(A,O2)) okO=0;
    if(!okO) pruned++; else rec(i+1,A,O2,cnt); }
}
static int radf(int m){ int r=1; for(int d=2;d*d<=m;d++) if(m%d==0){ r*=d; while(m%d==0) m/=d; } return m>1? r*m : r; }
int main(int argc,char**argv){
  n=atoi(argv[1]); if(n<25||n>127){ fprintf(stderr,"25<=n<=127\n"); return 1; }
  f=n/2+n/3-n/6; sz=f+1; kmax=n/3+1;
  for(int m=1;m<=n;m++){ R[m]=radf(m); W[m]=0; for(int q=2;q<=m;q++) if(isprime(q)&&R[m]%q==0) W[m]++; }
  for(int m=1;m<=n;m++){ bigp[m]=0; }
  ncl=0;
  for(int P=2;P<=n;P++) if(isprime(P)&&P*P>n){ int k=n/P,c; for(c=0;c<ncl;c++) if(clk[c]==k) break;
    if(c==ncl){ clk[c]=k; cln[c]=0; ncl++; } clp[c][cln[c]++]=P; for(int u=1;u<=k;u++) bigp[P*u]=P; }
  for(int c=0;c<ncl;c++){ int k=clk[c], P=clp[c][0]; nup[c]=0; for(int u=1;u<=k;u++) upos[c][nup[c]++]=u;
    for(int a=0;a<nup[c];a++) for(int b=a+1;b<nup[c];b++){ int x=upos[c][a], y=upos[c][b];
      if(W[P*y]<W[P*x] || (W[P*y]==W[P*x] && y<x)){ upos[c][a]=y; upos[c][b]=x; } } }
  long M=n+1;
  int cnt1=0;
  for(int m=1;m<=n;m++){ tierv[m]=(isprime(m)&&6*m>n)?0:1; gv[m]=bigp[m]? m/bigp[m] : m;
    phi[m]=tierv[m]*M*M+W[m]*M+gv[m]; if(m>=2 && tierv[m]==1) cnt1++; }
  if(!(cnt1>=sz)){ fprintf(stderr,"Lemma 2 precondition fails\n"); return 1; }
  for(int m=1;m<=n;m++){ nbr[m]=0; succ[m]=0; for(int u=1;u<=n;u++){ if(u!=m && gcdi(u,m)==1) nbr[m]|=B(u);
      if(u!=m && R[u]%R[m]==0 && (R[u]!=R[m] || m<u)) succ[m]|=B(u); } }
  for(int p=1;p<=n;p++){ prmrule[p]=0; need2out[p]=0; }
  for(int p=2;p<=n;p++) if(isprime(p)){ int j=n/p; if(j<2) continue; long pr=1; for(int q=2;q<=j;q++){ if(isprime(q)) pr*=q; if(pr>n) break; }
    if(pr>n || pr==p) continue; if(j==2 && tierv[p]!=0) continue;
    prmrule[p]=(int)pr; if(pr==2) need2out[p]=1; }
  /* top-down order: (W, value) decreasing */
  int t=0; for(int w=8;w>=0;w--) for(int m=n;m>=1;m--) if(W[m]==w) ord[t++]=m;
  rec(0,0,0,0);
  printf("n=%d sets=%lld fails=%lld earlypruned=%lld\n",n,sets,fails,pruned);
  return 0; }
