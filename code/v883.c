// Erdos #883 verifier via the up-set reduction.
// For n, enumerate down-sets O (radical-divisibility order, ties by value) of size rho-1, rho=n-f(n),
// canonical under swaps of primes P,Q > sqrt(n) with floor(n/P)=floor(n/Q); A=[n]\O, |A|=f(n)+1.
// For each A and each odd k in [3, kmax] (kmax = floor(n/3+1)) find a k-cycle in the coprime graph G(A).
// Options: argv[1]=n, argv[2]=size offset (0 => |O|=rho-1), argv[3]=kmax override (0 => default), argv[4]=canon(1/0)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 set;
#define BIT(m) (((set)1)<<((m)-1))
static int n, target, kmax, canon=1, brute=0, kmin=3; static long long failk[130];
static int radv[130], om[130], order[130];
static set pred[130], adj[130];
static long long leaves=0, canonleaves=0, nodes=0, cyclechecks=0;
static int nclass=0, classk[130], classsz[130], classp[130][130];
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int popc(set s){return __builtin_popcountll((unsigned long long)s)+__builtin_popcountll((unsigned long long)(s>>64));}
static int lowbit(set s){unsigned long long lo=(unsigned long long)s; if(lo) return __builtin_ctzll(lo)+1; return __builtin_ctzll((unsigned long long)(s>>64))+65;}
static set Aset; static int startv; static set allowed; static int K; static long long dfsnodes;
static int path[130];
static int dfs(int cur,int depth,set used){
  dfsnodes++;
  if(depth==K-1) return (adj[cur]&BIT(startv))!=0;
  set cand=adj[cur]&Aset&allowed&~used;
  if(depth==K-2) cand&=adj[startv];
  // order candidates by degree within A (low first) -- simple: iterate in two passes
  while(cand){ int v=lowbit(cand); cand&=~BIT(v);
    path[depth+1]=v;
    if(dfs(v,depth+1,used|BIT(v))) return 1; }
  return 0;
}
static int degA[130]; static int sorted_[130];
static int find_cycle(set A,int k, int *out){
  Aset=A; K=k; dfsnodes=0;
  int m=0; for(int v=1;v<=n;v++) if(A&BIT(v)){ degA[v]=popc(adj[v]&A); sorted_[m++]=v; }
  // sort by degree descending
  for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) if(degA[sorted_[j]]>degA[sorted_[i]]){int t=sorted_[i];sorted_[i]=sorted_[j];sorted_[j]=t;}
  set rest=A;
  for(int i=0;i<m;i++){ startv=sorted_[i]; rest&=~BIT(startv); allowed=rest; path[0]=startv;
    if(dfs(startv,0,BIT(startv))){ if(out) memcpy(out,path,sizeof(int)*k); return 1; } }
  return 0;
}
static int is_canon(set O){
  for(int c=0;c<nclass;c++){ int prev=1<<30; 
    for(int i=0;i<classsz[c];i++){ int P=classp[c][i]; int pat=0;
      for(int u=1;u<=classk[c];u++) if(O&BIT(P*u)) pat|=1<<(u-1);
      if(pat>prev) return 0; prev=pat; } }
  return 1;
}
static set O; static int verbose=0; static FILE*cert=NULL;
static long long fails=0;
static void leaf(){
  leaves++;
  if(canon && !is_canon(O)) return;
  canonleaves++;
  set A=0; for(int v=1;v<=n;v++) if(!(O&BIT(v))) A|=BIT(v);
  int cyc[130];
  for(int k=kmin;k<=kmax;k+=2){ cyclechecks++;
    if(!find_cycle(A,k,cyc)){ fails++; failk[k]++; if(verbose && fails<=20){ printf("NO C_%d for A=",k); for(int v=1;v<=n;v++) if(A&BIT(v)) printf("%d ",v); printf("\n"); } }
    else if(cert){ fprintf(cert,"%d:",k); for(int i=0;i<k;i++) fprintf(cert," %d",cyc[i]); fprintf(cert,"\n"); }
  }
}
static void rec(int i,int sz){
  nodes++;
  if(sz==target){ leaf(); return; }
  if(i==n) return;
  if(n-i < target-sz) return;
  int v=order[i];
  if(brute || (pred[v]&O)==pred[v]){ O|=BIT(v); rec(i+1,sz+1); O&=~BIT(v); }
  rec(i+1,sz);
}
static int rad(int m){int r=1;for(int d=2;d*d<=m;d++) if(m%d==0){r*=d; while(m%d==0) m/=d;} if(m>1) r*=m; return r;}
static int omg(int r){int c=0;for(int d=2;d*d<=r;d++) if(r%d==0){c++; r/=d;} return c+(r>1);}
static int isprime(int p){ if(p<2) return 0; for(int d=2;d*d<=p;d++) if(p%d==0) return 0; return 1;}
int main(int argc,char**argv){
  n=atoi(argv[1]); int off=argc>2?atoi(argv[2]):0; int ko=argc>3?atoi(argv[3]):0; canon=argc>4?atoi(argv[4]):1;
  if(argc>5 && strcmp(argv[5],"-")) cert=fopen(argv[5],"w"); if(argc>6) brute=atoi(argv[6]); if(argc>7) kmin=atoi(argv[7]); if(brute) canon=0;
  int f=n/2+n/3-n/6, rho=n-f; target=rho-1+off;
  kmax = ko? ko : (n+3)/3; // largest k <= n/3+1 : floor(n/3)+1
  kmax = ko? ko : n/3+1;
  for(int m=1;m<=n;m++){ radv[m]=rad(m); om[m]=omg(radv[m]); }
  for(int m=1;m<=n;m++){ adj[m]=0; pred[m]=0; for(int w=1;w<=n;w++){ if(w!=m && gcd(w,m)==1) adj[m]|=BIT(w);
      if(w!=m && radv[m]%radv[w]==0 && (radv[w]!=radv[m] || w<m)) pred[m]|=BIT(w);} }
  int idx=0; for(int o=0;o<=10;o++) for(int m=1;m<=n;m++) if(om[m]==o) order[idx++]=m;
  // classes of big primes P>sqrt(n), grouped by floor(n/P)
  for(int P=2;P<=n;P++) if(isprime(P) && P*P>n){ int k=n/P; int c; for(c=0;c<nclass;c++) if(classk[c]==k) break;
      if(c==nclass){ classk[c]=k; classsz[c]=0; nclass++; } classp[c][classsz[c]++]=P; }
  O=0; rec(0,0);
  printf("n=%d f=%d |A|=%d k<=%d leaves=%lld canonical=%lld cyclechecks=%lld FAILS=%lld\n",n,f,n-target,kmax,leaves,canonleaves,cyclechecks,fails);
  printf("failk:"); for(int k=3;k<=kmax;k+=2) printf(" %d:%s",k,failk[k]?"FAIL":"ok"); printf("\n");
  if(cert) fclose(cert);
  return 0;
}
