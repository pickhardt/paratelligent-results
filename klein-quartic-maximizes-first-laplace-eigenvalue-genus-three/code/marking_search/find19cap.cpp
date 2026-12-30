#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=unsigned long long;
U adj[64];long long cnt[64];int goal=19;
#define LOOP(x,S) for(U b##x=(S),x;b##x && (x=__builtin_ctzll(b##x),1);b##x&=b##x-1)
int pc(U x){return __builtin_popcountll(x);}
#include "sign.inc"
bool valid(U S,int v){
 U A=S&adj[v],B=S&~adj[v];
 if(pc(S&(255ULL<<((v>>3)*8)))>=2)return false;
 if((v>>3)==0)return false;
 LOOP(x,A)if(A>>(x^v)&1)return false;
 LOOP(x,A){
  U C=A&adj[x];
  LOOP(y,C){
  U D=C&adj[y];LOOP(z,D){U E=D&adj[z];LOOP(w,E)if(E&adj[w])return false;}
  }
 }
 return true;
}
void dfs(U S,U T,int k){
 if(k>=8&&!signs(S))return;cnt[k]++;if(k==goal){LOOP(x,S)cout<<x<<" ";cout<<endl;return;}
 while(pc(T)>=goal-k){
 int v=__builtin_ctzll(T);T&=T-1;
 U R=0;LOOP(x,T)if(valid(S|(1ULL<<v),x))R|=1ULL<<x;
 dfs(S|(1ULL<<v),R,k+1);
 }
}
int main(int argc,char**argv){
 for(int x=1;x<64;x++)for(int y=1;y<64;y++)if(__builtin_parity(((x>>3)&y)^((y>>3)&x)))adj[x]|=1ULL<<y;
 U S=0;for(int j=1;j<argc;j++)S|=1ULL<<atoi(argv[j]);
 U T=0; LOOP(x,(~S-1))if(valid(S,x))T|=1ULL<<x;dfs(S,T,pc(S));for(int i=3;i<=goal;i++)cout<<i<<" "<<cnt[i]<<endl;
}
