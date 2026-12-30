/* Numerical search for witnesses only. The separate verifier computes each
   inequality with outward-rounded interval arithmetic. */
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using V=array<double,12>;
constexpr double d=.491993281, h=4*d;
int cycles[7][4]={{0,3,1},{0,4,2},{1,5,2},{3,5,4},{0,3,5,2},{0,4,5,1},{1,3,4,2}};
int third[6][6];
struct Row {V c;double b,scale;int id;};
#define FOR for(int i=0;i<12;++i)
Row A[42];int m=0;
using W = pair<int,double>;
vector<W> witness;
V x,r;
long long totalRows=0,lowerCount=0;
double margin=1e-7;
int ids[30];
void add(V c,double b,double factor,int id){
  ids[id]=m; A[m++]={c,b,factor,id};
}
bool within(const vector<W>& w, double* slack=nullptr) {
  V g={};double b=0,sum=0;
  for(auto [idx,y]:w) {
    auto &e=A[ids[idx]]; y*=e.scale;
    sum+=y;b+=y*e.b;
    FOR g[i]+=y*e.c[i];
  }
  FOR b+=abs(g[i])*r[i];
  if(slack)*slack=-b/sum;
  return b < -margin*sum;
}
double score;
bool purecut(){
  score=1;
  witness.clear();
  for(int want=0;want<=1;want++)for(int j=0;j<m;j++)if((A[j].id%2)==want){
    auto &e=A[j]; double z=e.b;
    FOR z+=abs(e.c[i])*r[i]; 
    if(z < -margin){witness={{e.id,1}};return true;}
  }
  double a[48][14]={};
  int base[48],col[13];iota(base,base+48,0);iota(col,col+13,m+12);
  int rows=m+12;
  for(int i=0;i<m;i++){
    a[i][12]=-1;a[i][13]=A[i].b;
    for(int j=0;j<12;j++) {
      a[i][j]=A[i].c[j];
      a[i][13]+=a[i][j]*r[j];
    }
  }
  FOR {a[m+i][i]=1; a[m+i][12]=-1; a[m+i][13]=2*r[i];}
  a[rows][12]=1;
  // Shift the artificial variable by 2 so the optimal signed residual
  // remains useful for choosing a coordinate even on a failed cut.
  for(int u=0;u<rows;u++)a[u][13]-=2;
  auto pivot=[&](int u,int s){
    swap(base[u],col[s]);double v=1/a[u][s];a[u][s]=1;
    for(int k=0;k<14;k++)a[u][k]*=v;
    for(int i=0;i<=rows;i++)if(i!=u){
      double f=a[i][s];a[i][s]=0;
      for(int k=0;k<14;k++)a[i][k]-=a[u][k]*f;
    }
  };
  int u=0;
  for(int i=1;i<rows;i++)if(a[i][13]<a[u][13]) u=i;
  if(a[u][13]>=-margin) return false;
  pivot(u,12);
  for(int t=0;t<80;t++){
    int s=min_element(a[rows],a[rows]+13)-a[rows];
    if(a[rows][s]>-1e-10){
      score=-a[rows][13]-2;
      if(score<1.e-7)return false;
      for(int j=0;j<13;j++)if(col[j]<m && a[rows][j]>1e-16){
        auto &e=A[col[j]];
        witness.emplace_back(e.id,a[rows][j]/e.scale);
      }
      if(!within(witness))return false;
      sort(witness.begin(),witness.end(),[](W l,W r){return l.second<r.second;});
      for(int pass=1;pass>=0;--pass){
        for(size_t k=0;k<witness.size();){
          if(witness[k].first%2!=pass){k++;continue;}
          auto save=witness[k]; witness.erase(witness.begin()+k);
          if(!within(witness)){witness.insert(witness.begin()+k,save); k++;}
        }
      }
      return true;
    }
    int p=-1;double f=1e12;
    for(int i=0;i<rows;i++)if(a[i][s]>1e-10&&a[i][13]/a[i][s]<f){f=a[i][13]/a[i][s];p=i;}
    if(p<0)return false;
    pivot(p,s);
  }
  return false;
}
bool cut(bool improve){
  if(!purecut())return false;
  if(!improve||witness.size()<=2)return true;
  array<Row,42> orig;
  int n=m;
  copy(A,A+m,orig.begin());
  auto load=[](const Row& e){add(e.c,e.b,e.scale,e.id);};
  // Sparsify by removing a row and reoptimizing the surviving weights.
  auto best=witness;
  while(best.size()>2){
    bool done=true;
    const auto current=best;
    for(auto remove:current){
        m=0;
        for(auto [id,val]:current)if(id!=remove.first){
          for(int i=0;i<n;i++)if(orig[i].id==id)load(orig[i]);
        }
        if(purecut()&&witness.size()<best.size()){best=witness;done=false;break;}
    }
    if(done)break;
  }
  m=0;
  for(int i=0;i<n;i++)load(orig[i]);
  witness=best;
  return true;
}
void constraints(const V& L,const V& U){
  FOR {x[i]=(L[i]+U[i])*0.5;r[i]=(U[i]-L[i])*0.5;}
  double ch[6],sh[6];for(int i=0;i<6;i++){ch[i]=cosh(h+x[i]);sh[i]=sinh(h+x[i]);}
  m=0;
  struct EL{double p,q; V g;};
  EL e[6][6][2];
  for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(i+j!=5){
    int k=third[i][j];
    double C=(ch[i]*ch[j]+ch[k])/(sh[i]*sh[j]);
    for(int a:{-1,1}){
      V g={};double w=.5/(C+a);
      g[i]=w*(ch[j]/sh[j]-C*ch[i]/sh[i]);
      g[j]=w*(ch[i]/sh[i]-C*ch[j]/sh[j]);
      g[k]=w*sh[k]/(sh[i]*sh[j]);
      double z=r[i]+r[j]+r[k];
      double err=.125*z*z+.0211*(r[i]*r[i]+r[j]*r[j]);
      e[j][i][(a+1)/2]=e[i][j][(a+1)/2]={sqrt((C+a)/2),err,g};
    }
  }
  for(int k=0;k<15;k++){
    int n=k<12?3:4;int *c=cycles[n==3?k/3:k-8];
    double T=0,F=0;V g={},G={};
    for(int b=0;b<(1<<n);b++){
      double z=.5,er=0,u=0;V v={};
      for(int j=0;j<n;j++){
        int l=c[j],o=(j+1)%n;int w=n==4?0:(j==k%3?1:-1);
        double s=((b>>j)&1)-.5;
        auto &p=e[l][c[o]][1-(((b>>j)^(b>>o))&1)];
        z*=p.p;er+=p.q;u+=s*(x[l+6]+d+w*(h+x[l]));
        v[l+6]+=s;v[l]+=s*w;
        FOR v[i]+=p.g[i];
      }
      z*=exp(u);double R=0;FOR R+=abs(v[i])*r[i];
      double b1=z*exp(er),eR=exp(R),t=b1*(eR-1/eR)*.5/R;
      T+=z; F+=b1*(eR+1/eR)*.5;FOR {g[i]+=z*v[i];G[i]-=t*v[i];}
    }
    FOR {g[i]/=T;G[i]/=F;}
    if(k!=0)add(g,log(cosh(2.095001)/T),T,2*k);
    add(G,1-cosh(1.964659)/F,F,2*k+1);
  }
}
long long nodes=0,good=0,hist[15]={};
int maxdep=0;

using Cert=vector<W>;
long long groups=0,maxgroup=0, certificates=0;
void printcut(const Cert &a) {
    assert(!a.empty());totalRows+=a.size();hist[a.size()]++;certificates++;
    double maxw=0;for(auto [id,y]:a)maxw=max(maxw,y);
    cout<<13+a.size();
    for(auto [id,y]:a) {
      if(id%2)lowerCount++;
      cout<<' '<<id<<' '<<(a.size()==1 ? 1 : max(1LL,llround(y/maxw*1e18)));
    }
    cout<<'\n';
}
bool allcuts(const V& L,const V& U,bool write=true){
  constraints(L,U);
  // Each branch constructs an ordinary positive witness on rows not omitted by the case.
  if (!cut(write))return false;
  auto cost=[](const Cert& a) {
      int t=0;
      for(auto [i,y]:a)t+= i%2==0?1:2;
      return t;
  };
  const int cases[]={1,3,4,5,6,7,8};
  auto masks=[&](const Cert& a){
    int b=127; 
    for(auto [id,y]:a)for(int k=0;k<7;k++)if(id==cases[k]*2)b&=~(1<<k);
    return b;
  };
  if(masks(witness)==127){if(write)printcut(witness);return true;}
  array<Row,42> store;
  copy(A,A+m,store.begin());
  int n=m;
  auto again=[&](int mask){
    m=0;
    for(int i=0;i<n;i++){
      auto &r=store[i];
      bool ok=true;
      for(int k=0;k<7;k++)if((mask>>k&1)&&r.id==cases[k]*2)ok=false;
      if(ok)add(r.c,r.b,r.scale,r.id);
    }
    return cut(write);
  };
  vector<Cert> lst{witness};
  if(again(127)){if(write)printcut(witness);return true;}
  int known=masks(lst[0]);
  while(known!=127){
    if(!again(1<<__builtin_ctz((unsigned)127^known)))return false;
    known|=masks(witness);
    lst.push_back(witness);
  }
  // Delete redundant witnesses.
  sort(lst.begin(),lst.end(),[&](auto&a,auto&b){return cost(a)>cost(b);});
  for(size_t k=0;k<lst.size();){
    int covered=0;
    for(size_t j=0;j<lst.size();j++)if(j!=k)covered|=masks(lst[j]);
    if(covered==127)lst.erase(lst.begin()+k);
    else k++;
  }
  if(!write)return true;
  maxgroup=max(maxgroup,(long long)lst.size());
  if(lst.size()>1){groups++;cout<<"13 "<<lst.size()<<'\n';}
  for(auto &a:lst)printcut(a);
  return true;
}

void search(V L,V U,int depth){
  nodes++;maxdep=max(depth,maxdep);
  int s=-1;double w=-1;bool ok=1;
  FOR{
    if(L[i]<-(i<6?.02989999999:.04989999999)||U[i]>(i<6?.02989999999:.04989999999))ok=0;
    double z=(U[i]-L[i])*(i<6?2:1);
    if(z>w){s=i;w=z;}
  }
  if(ok){good++;cout<<"12\n";return;}
  if(allcuts(L,U))return;
  if(depth>=110||nodes>3000000){cerr<<"failed at "<<depth<<" nodes "<<nodes<<endl;exit(1);}
  // Look one step ahead. Prefer more rejected children and break
  // ties by the sum of the unresolved signed residuals.
  int best=0; double bestW=-1e12;
  for(int k=0;k<12;k++){
    double W=(U[k]-L[k])*(k<6?2:1);
    if(W<w*0.36)continue;
    V A=U,B=L; A[k]=B[k]=(L[k]+U[k])*.5;
    bool left=allcuts(L,A,false);double u=left?0:score;
    bool right=allcuts(B,U,false);double v=right?0:score;
    int q=left+right;
    double z=u+v;
    if(q>best || (q==best&&z>bestW)){best=q;bestW=z;s=k;}
    if(best==2)break;
  }
  cout<<s<<'\n';
  double z=(U[s]+L[s])/2;
  V V1=U;V1[s]=z;search(L,V1,depth+1);L[s]=z;search(L,U,depth+1);
}
int main(int argc,char**){
  ios::sync_with_stdio(false);
  if(argc!=1)return 1;
  for(int t=0;t<4;t++)for(int j=0;j<3;j++){
    auto &row=cycles[t];third[row[j]][row[(j+1)%3]]=third[row[(j+1)%3]][row[j]]=5-row[(j+2)%3];
  }
  V L,U;FOR {L[i]=i<6?-.00332:-6;U[i]=i<6?.128:6;}
  search(L,U,0);
  cerr<<"groups="<<groups<<" maxgroup="<<maxgroup<<" certs="<<certificates<<" nodes="<<nodes<<" accepts="<<good<<" single="<<hist[1]<<" rows="<<totalRows<<" lower="<<lowerCount<<" depth="<<maxdep<<"\n";
}
