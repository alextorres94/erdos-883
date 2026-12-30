// Erdos #883 verifier (v4): up-set reduction (Lemma 2), lex-canonical big-prime symmetry (Lemma 3), local Phi-maximality filter.
// Usage: ./verify883 n [kmax(0=floor(n/3)+1)] [forcebig(1)] [certfile or -] [usefilter(1)]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 set;
#define BIT(m) (((set)1)<<((m)-1))
static int n, target, kmax, forcebig=1;
static int radv[130], om[130], order[130], nord;
static set pred[130], adj[130];
static long long leaves=0, cyclechecks=0, fails=0, dfstot=0, failk[130];
static int clsOf[130], idxIn[130], clsP[130][130], clsSz[130], ncls=0, clsK[130];
static int prevInCls[130]; // for block element m=P*u with P not first in class: the element P_prev*u
static int pairIdx[130];   // index of consecutive pair (P_prev,P) for that element
static int eqstate[1000];
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int popc(set s){return __builtin_popcountll((unsigned long long)s)+__builtin_popcountll((unsigned long long)(s>>64));}
static int lowbit(set s){unsigned long long lo=(unsigned long long)s; if(lo) return __builtin_ctzll(lo)+1; return __builtin_ctzll((unsigned long long)(s>>64))+65;}
static set Aset, allowed; static int startv, K; static long long dfsnodes;
static int path[130]; static FILE*cert=NULL;
static int dfs(int cur,int depth,set used){
  dfsnodes++;
  if(depth==K-1) return (adj[cur]&BIT(startv))!=0;
  set cand=adj[cur]&Aset&allowed&~used;
  if(depth==K-2) cand&=adj[startv];
  while(cand){ int v=lowbit(cand); cand&=~BIT(v); path[depth+1]=v;
    if(dfs(v,depth+1,used|BIT(v))) return 1; }
  return 0;
}
static int degA[130], srt[130];
static int find_cycle(set A,int k){
  Aset=A; K=k; dfsnodes=0; int m=0;
  for(int v=1;v<=n;v++) if(A&BIT(v)){ degA[v]=popc(adj[v]&A); srt[m++]=v; }
  for(int i=1;i<m;i++){ int x=srt[i],j=i; while(j>0 && degA[srt[j-1]]<degA[x]){ srt[j]=srt[j-1]; j--; } srt[j]=x; }
  set rest=A; int ok=0;
  for(int i=0;i<m && !ok;i++){ startv=srt[i]; rest&=~BIT(startv); allowed=rest; path[0]=startv;
    if(dfs(startv,0,BIT(startv))) ok=1; }
  dfstot+=dfsnodes; return ok;
}
static set O; static int tier[130], gkey[130]; static long long filtered=0; static int usefilter=1;
static int phigt(int v,int w){ // phi(v) > phi(w)
  if(tier[v]!=tier[w]) return tier[v]>tier[w];
  if(om[v]!=om[w]) return om[v]>om[w];
  return gkey[v]>gkey[w]; }
static void leaf(){
  set A=0; for(int v=1;v<=n;v++) if(!(O&BIT(v))) A|=BIT(v);
  if(usefilter){
    for(int w=1;w<=n;w++) if(A&BIT(w)) for(int v=1;v<=n;v++) if((O&BIT(v)) && phigt(v,w)){
      if(((adj[v]&A&~BIT(w))&~adj[w])==0){ filtered++; return; } }
  }
  leaves++;
  if(cert){ fprintf(cert,"A"); for(int v=1;v<=n;v++) if(A&BIT(v)) fprintf(cert," %d",v); fprintf(cert,"\n"); }
  for(int k=3;k<=kmax;k+=2){ cyclechecks++;
    if(!find_cycle(A,k)){ fails++; failk[k]++; if(getenv("V") && fails<=10){ printf("NO C_%d for A=",k); for(int v=1;v<=n;v++) if(A&BIT(v)) printf("%d ",v); printf("\n"); } }
    else if(cert){ fprintf(cert,"%d",k); for(int i=0;i<k;i++) fprintf(cert," %d",path[i]); fprintf(cert,"\n"); } }
}
static set Dm; static set implOut[130], implIn[130]; static int earlyprune=1; static long long pruned=0;
static set notO_upper(){ set U=0; for(int v=1;v<=n;v++) if(!(O&BIT(v))) U|=BIT(v); return U; }
static set ALL;
static int bad_pair(int w,int v,set Asup){ // swap w (in A) -> v (in O) certainly valid & improving
  return phigt(v,w) && (((adj[v]&Asup&~BIT(w))&~adj[w])==0); }
static void rec(int i,int sz){
  if(sz==target){ leaf(); return; }
  if(i==nord) return;
  if(nord-i < target-sz) return;
  int v=order[i];
  int pi=pairIdx[v], pv=prevInCls[v];
  set Dsave=Dm; Dm|=BIT(v);
  // option: put v in O
  if((pred[v]&O)==pred[v] && (implOut[v]&Dsave&~O)==0){
    int okc=1, saved=0;
    if(pi>=0 && eqstate[pi] && !(O&BIT(pv))) okc=0; // previous block has 0 here, equal so far -> would make later pattern bigger
    if(okc){ O|=BIT(v);
      int ok2=1;
      if(earlyprune){ set Asup=ALL&~O; set decA=Dsave&~O;
        set t=decA; while(t){ int w=lowbit(t); t&=~BIT(w); if(bad_pair(w,v,Asup)){ ok2=0; break; } } }
      if(ok2) rec(i+1,sz+1); else pruned++;
      O&=~BIT(v); }
  }
  // option: keep v in A
  if((implIn[v]&Dsave&O)==0){
    int ok3=1;
    if(earlyprune){ set Asup=ALL&~O; set t=Dsave&O; while(t){ int u=lowbit(t); t&=~BIT(u); if(bad_pair(v,u,Asup)){ ok3=0; break; } } }
    if(!ok3) pruned++; else
  { int saved= pi>=0 ? eqstate[pi] : 0;
    if(pi>=0 && eqstate[pi] && (O&BIT(pv))) eqstate[pi]=0; // previous has 1, this has 0 -> strictly greater
    rec(i+1,sz);
    if(pi>=0) eqstate[pi]=saved; } }
  Dm=Dsave;
}
static int rad(int m){int r=1;for(int d=2;d*d<=m;d++) if(m%d==0){r*=d; while(m%d==0) m/=d;} if(m>1) r*=m; return r;}
static int omg(int r){int c=0;for(int d=2;d*d<=r;d++) if(r%d==0){c++; r/=d;} return c+(r>1);}
static int isprime(int p){ if(p<2) return 0; for(int d=2;d*d<=p;d++) if(p%d==0) return 0; return 1;}
static int bigP[130];
static int keyU[130], keyP[130];
int main(int argc,char**argv){
  n=atoi(argv[1]); if(argc>2) kmax=atoi(argv[2]); if(argc>3) forcebig=atoi(argv[3]); if(argc>4 && strcmp(argv[4],"-")) cert=fopen(argv[4],"w"); if(argc>5) usefilter=atoi(argv[5]);
  int f=n/2+n/3-n/6, rho=n-f;
  if(!kmax) kmax=n/3+1;
  for(int m=1;m<=n;m++){ radv[m]=rad(m); om[m]=omg(radv[m]); }
  for(int m=1;m<=n;m++){ adj[m]=0; pred[m]=0; for(int w=1;w<=n;w++){ if(w!=m && gcd(w,m)==1) adj[m]|=BIT(w);
      if(w!=m && radv[m]%radv[w]==0 && (radv[w]!=radv[m] || w<m)) pred[m]|=BIT(w);} }
  // big prime classes (P*P>n), by floor(n/P)
  for(int m=1;m<=n;m++){ bigP[m]=0; pairIdx[m]=-1; prevInCls[m]=0; }
  for(int P=2;P<=n;P++) if(isprime(P)&&P*P>n){ int k=n/P,c; for(c=0;c<ncls;c++) if(clsK[c]==k) break;
     if(c==ncls){clsK[c]=k;clsSz[c]=0;ncls++;} clsP[c][clsSz[c]++]=P; }
  int npair=0;
  for(int c=0;c<ncls;c++) for(int i=0;i<clsSz[c];i++){ int P=clsP[c][i];
     for(int u=1;u<=clsK[c];u++){ bigP[P*u]=P; if(i>0){ prevInCls[P*u]=clsP[c][i-1]*u; pairIdx[P*u]=npair+i-1; } }
     if(i==clsSz[c]-1) npair+=clsSz[c]-1; }
  for(int i=0;i<npair;i++) eqstate[i]=1;
  for(int m=1;m<=n;m++){ tier[m]= (isprime(m) && 6*m>n) ? 0 : 1; gkey[m]= bigP[m]? m/bigP[m] : m; }
  { int cnt1=0; for(int m=2;m<=n;m++) if(tier[m]==1) cnt1++;
    if(usefilter && !(cnt1+1 > f+1)){ printf("filter precondition fails at n=%d\n",n); usefilter=0; } }
  // forced: 1, primes > n/2 (if rho >= beta+2)
  int beta=0; for(int p=n/2+1;p<=n;p++) if(isprime(p)) beta++;
  O=BIT(1); int forced=1;
  if(forcebig && rho>=beta+2){ for(int p=n/2+1;p<=n;p++) if(isprime(p)){ O|=BIT(p); forced++; pairIdx[p]=-1; } }
  else forcebig=0;
  target=rho-1;
  // order: by omega, then key (u,P)
  nord=0;
  for(int o=0;o<=10;o++){ int buf[130],nb=0;
    for(int m=1;m<=n;m++) if(om[m]==o && !(O&BIT(m))){ buf[nb++]=m; keyU[m]= bigP[m]? m/bigP[m] : m; keyP[m]= bigP[m]; }
    for(int i=1;i<nb;i++){ int x=buf[i],j=i; while(j>0 && (keyU[buf[j-1]]>keyU[x] || (keyU[buf[j-1]]==keyU[x] && keyP[buf[j-1]]>keyP[x]))){ buf[j]=buf[j-1]; j--; } buf[j]=x; }
    for(int i=0;i<nb;i++) order[nord++]=buf[i]; }
  ALL=0; for(int m=1;m<=n;m++) ALL|=BIT(m);
  for(int m=1;m<=n;m++){ implOut[m]=0; implIn[m]=0; }
  if(usefilter) for(int p=2;p<=n;p++) if(isprime(p)){ int j=n/p; if(j<2) continue; int pr=1; for(int q=2;q<=j && pr<=n;q++) if(isprime(q)) pr*=q;
      if(pr>n) continue; if(j==2 && tier[p]!=0) continue; if(pr==p) continue;
      implOut[pr]|=BIT(p); implIn[p]|=BIT(pr); }
  Dm=O; if(!usefilter) earlyprune=0;
  rec(0,forced);
  printf("n=%d f=%d |A|=%d k<=%d forcedbig=%d pruned=%lld filtered=%lld cases=%lld cyclechecks=%lld dfsnodes=%lld FAILS=%lld\n",n,f,f+1,kmax,forcebig,pruned,filtered,leaves,cyclechecks,dfstot,fails);
  printf("failk:"); for(int k=3;k<=kmax;k+=2) printf(" %d:%s",k,failk[k]?"FAIL":"ok"); printf("\n");
  if(cert) fclose(cert);
  return 0;
}
