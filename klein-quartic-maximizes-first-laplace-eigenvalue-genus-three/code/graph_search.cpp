// Independent check of the graph step. Labels 1..63, form <(p,x),(q,y)> = p.y+q.x over F2.
// Seeds: k disjoint labels in the projection-0 plane (all choices up to Witt: zero-sum or not),
// plus EVERY legal triple in EVERY nonzero projection group (or pair in group 2 with all groups <=2, k=5).
// Claim: no 19 distinct labels extend a seed with (a) no k+1 disjoint, (b) no crossing pair whose
// sum is present, (c) solvable diamond sign equations.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <atomic>
#include <thread>
using namespace std; using U=uint64_t; using W=__uint128_t;
static U adj[64]; static int form(int a,int b){return __builtin_parity(((a>>3)&(b&7))^((b>>3)&(a&7)));}
static bool indep(U s,int k){ if(k==0)return true; if(__builtin_popcountll(s)<k)return false;
  while(s){int x=63-__builtin_clzll(s); s&=~(1ull<<x); if(indep(s&~adj[x],k-1))return true;} return false;}
static bool signs(U set){ int v[20],n=0; for(U s=set;s;s&=s-1)v[n++]=__builtin_ctzll(s);
  W e[20][20]={},piv[128]={}; int m=0;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(adj[v[i]]>>v[j]&1){ if(m>=126)return true; ++m; e[i][j]=W(1)<<m; e[j][i]=e[i][j]|1;}
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(e[i][j])for(int c=0;c<n;c++)if(e[c][i]&&e[c][j])for(int d=0;d<c;d++)
   if(!e[c][d]&&e[d][i]&&e[d][j]){ W r=e[c][i]^e[c][j]^e[d][i]^e[d][j];
     while(r>1){int b=(r>>64)?127-__builtin_clzll(U(r>>64)):63-__builtin_clzll(U(r)); if(!piv[b]){piv[b]=r;break;} r^=piv[b];}
     if(r==1)return false;} return true;}
struct Run{int k;bool cap;U found=0,nodes=0;
 bool ok(U s,int x){ if(indep(s&~adj[x]&~(1ull<<x),k))return false;
  for(U t=s&adj[x];t;t&=t-1)if(s>>(x^__builtin_ctzll(t))&1)return false;
  if(cap&&__builtin_popcountll(s&(255ull<<(8*(x>>3))))>=2)return false; 
  return true;}
 void go(U s,U c){ nodes++; int n=__builtin_popcountll(s); if(n==19){found++;return;}
  U g=0; for(U t=c;t;t&=t-1){int x=__builtin_ctzll(t); if(ok(s,x))g|=1ull<<x;}
  while(g){ if(n+__builtin_popcountll(g)<19)return; int x=__builtin_ctzll(g); g&=g-1; U t=s|1ull<<x;
   if(n+1<8||signs(t))go(t,g);} } };
int main(){ for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(form(a,b))adj[a]|=1ull<<b;
 struct J{int k;bool cap;U s;}; vector<J> js; long skipped=0;
 vector<pair<int,vector<int>>> bases={{3,{1,2,3}},{3,{1,2,4}},{4,{1,2,4,7}},{4,{1,2,3,4}},{5,{1,2,3,4,5}}};
 for(auto&b:bases){U B=0;for(int x:b.second)B|=1ull<<x;
  auto legal=[&](U t){for(U a=t;a;a&=a-1)for(U c=t&adj[__builtin_ctzll(a)];c;c&=c-1)if((t>>(__builtin_ctzll(a)^__builtin_ctzll(c)))&1)return false;return true;};
  for(int p=1;p<8;p++)for(int i=0;i<8;i++)for(int j=0;j<i;j++)for(int l=0;l<j;l++){U t=B|1ull<<(8*p+i)|1ull<<(8*p+j)|1ull<<(8*p+l);
    if(!legal(t)||indep(t,b.first+1))skipped++; else js.push_back({b.first,false,t});}
  if(b.first==5)for(int i=0;i<8;i++)for(int j=0;j<i;j++){U t=B|1ull<<(16+i)|1ull<<(16+j); if(!legal(t))skipped++; else js.push_back({5,true,t});}}
 atomic<size_t> nx{0}; atomic<U> f{0},nodes{0}; vector<thread> th; atomic<U> per[6]={};
 for(int i=0;i<6;i++)th.emplace_back([&]{size_t q;while((q=nx++)<js.size()){Run r{js[q].k,js[q].cap};U c=0;for(int x=8;x<64;x++)if(!(js[q].s>>x&1))c|=1ull<<x;
   if(signs(js[q].s))r.go(js[q].s,c); f+=r.found;nodes+=r.nodes;per[js[q].k]++;}});
 for(auto&t:th)t.join();
 printf("seeds k=3:%llu k=4:%llu k=5:%llu, illegal seeds skipped %ld, nodes %llu, 19-sets found %llu\n",(unsigned long long)per[3],(unsigned long long)per[4],(unsigned long long)per[5],skipped,(unsigned long long)nodes,(unsigned long long)f);}
