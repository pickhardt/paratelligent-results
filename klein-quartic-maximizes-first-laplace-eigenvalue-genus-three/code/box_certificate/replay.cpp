// A stand-alone integer replay of the cells and all inequalities in joint.txt.
// No calls into the search program. All real intervals have denominator 2^44.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
using namespace std;
using Z=int64_t;
using W=__int128;
constexpr Z M=Z(1)<<44;
static int nodes=0,targets=0,groups=0,rejected=0,certs=0,rowCount=0,maxDepth=0;
static Z worst=numeric_limits<Z>::min();
static void require(bool ok,const char *why) {
  if (!ok) throw runtime_error(string(why)+" at node "+to_string(nodes));
}
// The narrow endpoints are always strictly inside [-2^63,2^63].
// Thus all products fit into signed 128-bit integers, including negation.
static inline Z narrow(W x){
  require(x<=numeric_limits<Z>::max() && x>=-W(numeric_limits<Z>::max()), "overflow");
  return Z(x);
}
static inline Z down(W x,Z q) {
  require(q>0,"bad division");
  return narrow(x<0 ? -((-x+q-1)/q) : x/q);
}
static inline Z up(W x,Z q){ return -down(-x,q); }
struct I{
  Z l=0,h=0;
  I()=default;
  I(Z a,Z b):l(a),h(b){require(a<=b,"empty interval");}
};
I num(Z a,Z b=1){ return {down(W(a)*M,b),up(W(a)*M,b)}; }
I operator+(I a,I b){return {narrow(W(a.l)+b.l),narrow(W(a.h)+b.h)};}
I operator-(I a){return {-a.h,-a.l};}
I operator-(I a,I b){return a+(-b);}
I operator*(I a,I b){
  W p=W(a.l)*b.l,q=W(a.h)*b.l,r=W(a.l)*b.h,s=W(a.h)*b.h;
  return {down(min(min(p,q),min(r,s)),M),up(max(max(p,q),max(r,s)),M)};
}
I operator/(I a,Z b){return {down(a.l,b),up(a.h,b)};}
I operator/(I a,I b){
  require(b.l>0,"nonpositive denominator");
  return {down(W(a.l)*M,a.l<0?b.l:b.h),up(W(a.h)*M,a.h<0?b.h:b.l)};
}
I absolute(I a){return a.l>=0?a:a.h<=0?-a:I(0,max(-a.l,a.h));}
I sq(I a){return a*a;}
// For |x|<=20, |x/64|<=5/16. The error after degree 15 is bounded by
// 2*(5/16)^16/16! < 2^-44, and the interval then undergoes six squarings.
I exponential(I x) {
  require(absolute(x).h<=20*M, "exp outside certified range");
  I a=x/64,t=num(1);
  for(int i=15;i>0;i--)t=num(1)+(a*t)/i;
  t=t+I(-1,1);
  for(int i=0;i<6;i++)t=sq(t);
  return t;
}
I ch(I a){return (exponential(a)+exponential(-a))/2;}
I sh(I a){return (exponential(a)-exponential(-a))/2;}
// Integer bisection gives a lower square root and one more unit gives an upper.
Z floorroot(Z a){
  require(a>=0,"negative square root");
  Z l=0,h=1024*M;
  while(h-l>1){Z m=l+(h-l)/2;if(W(m)*m<=W(a)*M)l=m;else h=m;}
  return l;
}
I root(I a){return {floorroot(a.l),floorroot(a.h)+1};}
// For x in [1/2,2], put w=(x-1)/(x+1). The series remainder at
// degree 31 is at most 2/(33*3^33*(1-1/9)) < 2^-44.
I logcore(I x){
  require(x.l>=M/2&&x.h<=2*M,"log outside certified range");
  I w=(x-num(1))/(x+num(1)), t;
  for(int i=31;i>=1;i-=2)t=num(1,i)+sq(w)*t;
  return num(2)*w*t+I(-1,1);
}
I logarithm(I x){
  static const I log2=logcore(num(2));
  require(x.l>0,"log of nonpositive number");
  int k=0;
  while(x.h>2*M){x=x/2;k++;}
  while(x.l<M/2){x=x+x;k--;}
  return logcore(x)+num(k)*log2;
}
using V=array<I,12>;
struct Cell {V lo,hi;};
struct Row {V a; I b;};
I support(const V&a,const V&r) {
  I s;
  for(int j=0;j<12;j++)s=s+absolute(a[j])*r[j];
  return s;
}
// Precisely the table used by Tetra.word (labels have offset zero).
constexpr int cycles[7][4]={{0,3,1},{0,4,2},{1,5,2},{3,5,4},{0,3,5,2},{0,4,5,1},{1,3,4,2}};
constexpr int third[6][6]={{0,2,1,4,3,0},{2,0,0,5,0,3},{1,0,0,0,5,4},
  {4,5,0,0,0,1},{3,0,5,0,0,2},{0,3,4,1,2,0}};
struct Link {I factor,error,di,dj,dk;};
// Recompute the logarithmic seam derivatives in plus/minus coordinates.
// These are deliberately independent of the solver's C = cosh(seam) formula.
struct At {
  V x,r;
  Link memo[6][6][2];
  bool marked[6][6][2]={};
  explicit At(const Cell &b){
    for(int i=0;i<12;i++){
      x[i]=(b.lo[i]+b.hi[i])/2;r[i]=(b.hi[i]-b.lo[i])/2;
      require(r[i].l>0,"nonpositive width");
      if(i<6)require(b.lo[i].l>=num(196465,100000).h,"guard");
    }
  }
  const Link& link(int i,int j,int sign){
    int k=third[i][j];
    Link &a=memo[i][j][sign>0];bool& m=marked[i][j][sign>0];
    if(!m){
      I p=(x[i]+num(sign)*x[j]+x[k])/2, q=(x[i]+num(sign)*x[j]-x[k])/2;
      I cp=ch(p),cq=ch(q),sp=sh(p),sqv=sh(q),si=sh(x[i]),sj=sh(x[j]);
      I tp=sp/cp,tq=sqv/cq;
      a.factor=root((cp*cq)/(si*sj));
      a.error=sq(r[i]+r[j]+r[k])/8+num(211,10000)*(sq(r[i])+sq(r[j]));
      a.di=(tp+tq)/4-ch(x[i])/si/2;
      a.dj=num(sign)*(tp+tq)/4-ch(x[j])/sj/2;
      a.dk=(tp-tq)/4;
      m=true;
    }
    return a;
  }
  Row eval(int id){
    int a=id/2,n=a<12?3:4;const int *c=cycles[a<12?a/3:a-8];
    bool lower=id%2;
    V grad={};I T;
    for(int mask=0;mask<(1<<n);mask++){
      V v={};I z=num(1,2),rem,off;
      for(int j=0;j<n;j++){
        int q=(j+1)%n,i=c[j],k=c[q],l=third[i][k];
        int si=(mask>>j&1)?1:-1,sk=(mask>>q&1)?1:-1;
        const Link &e=link(i,k,si*sk);
        z=z*e.factor;rem=rem+e.error;
        int shift=(n==4?0:j==a%3?1:-1);
        off=off+num(si,2)*(x[6+i]+num(shift)*x[i]);
        v[i+6]=v[i+6]+num(si,2);
        v[i]=v[i]+num(si*shift,2)+e.di;
        v[k]=v[k]+e.dj;
        v[l]=v[l]+e.dk;
      }
      z=z*exponential(off);
      if(lower){
        I u=support(v,r), b=z*exponential(rem);
        T=T+b*ch(u);
        z=-b*(sh(u)/u);
      }else T=T+z;
      for(int j=0;j<12;j++)grad[j]=grad[j]+z*v[j];
    }
    static const I low=ch(num(1964659,1000000)),hi=ch(num(2095001,1000000));
    return {grad, lower?T-low:T*logarithm(hi/T)};
  }
};
constexpr int omitted[]={1,3,4,5,6,7,8};
static ifstream dataFile;
Z take(Z limit){
  Z a;
  require(bool(dataFile>>a)&&a>=0&&a<=limit,"invalid token");
  return a;
}
int reject(At&a,int tag){
  require(tag>=14&&tag<=26,"bad rejection size");
  certs++;
  V g={};I q;
  int mask=127;
  for(int i=0;i<tag-13;i++){
    int id=take(29);Z w=take(1000000000000000000LL);
    require(w>0&&id!=0,"invalid witness");
    for(int k=0;k<7;k++)if(id==2*omitted[k])mask&=~(1<<k);
    rowCount++;
    Row z=a.eval(id); I t=tag==14?num(1):num(w,1000000000000000000LL);
    q=q+t*z.b;
    for(int j=0;j<12;j++)g[j]=g[j]+t*z.a[j];
  }
  q=q+support(g,a.r);
  require(q.h<0,"dual inequality failed");
  worst=max(worst,q.h);
  return mask;
}
I binary(int i){
  I b=num(8862963027921551LL,18014398509481984LL);
  return (i<6?num(4):num(1))*b;
}
void replay(Cell b,int depth){
  maxDepth=max(depth,maxDepth);
  require(depth<=120 && ++nodes<1000000,"size limit");
  int tag=take(26);
  if(tag<12){
    I mid=(b.lo[tag]+b.hi[tag])/2;
    Cell left=b;left.hi[tag]=mid;
    replay(left,depth+1);
    b.lo[tag]=mid;
    replay(b,depth+1);
  }else if(tag==12){
    targets++;
    for(int i=0;i<12;i++){
      I c=binary(i),r=i<6?num(299,10000):num(499,10000);
      require((c-r).h<=b.lo[i].l&&b.hi[i].h<=(c+r).l,"not in target");
    }
  }else{
    rejected++;
    At a(b);
    int covered=0;
    if(tag>13) covered=reject(a,tag);
    else {
      groups++;int k=take(7);require(k>=2,"empty group");
      for(int j=0;j<k;j++)covered|=reject(a,take(26));
    }
    require(covered==127,"missing case");
  }
}
int main(int argc,char**argv){
  try{
    require(argc==2,"expected a filename");
    dataFile.open(argv[1]);
    Cell b;
    for(int i=0;i<12;i++){
      b.lo[i]=binary(i)-(i<6?num(332,100000):num(6));
      b.hi[i]=binary(i)+(i<6?num(128,1000):num(6));
    }
    replay(b,0);
    dataFile>>ws;require(dataFile.eof()&&!dataFile.bad(),"trailing input or I/O failure");
    cout<<"nodes "<<nodes<<", depth "<<maxDepth<<", target leaves "<<targets<<", rejected leaves "<<rejected<<"\n"
        <<"grouped leaves "<<groups<<", inequalities "<<certs<<", rows "<<rowCount
        <<", largest upper endpoint "<<worst<<"/"<<M<<"\n";
  }catch(const exception&e){cerr<<e.what()<<'\n';return 1;}
}
