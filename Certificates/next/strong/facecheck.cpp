#include <algorithm>
#include <cstdint>
#include <limits>
#include <cstring>
using namespace std;
using I=int64_t;
using Wide=__int128;
constexpr int N=22,D=7,M=231,L=48;
constexpr I unit=I(1)<<30,invalid=numeric_limits<I>::min();
struct Tensor{I a[216];};
static inline int key(int i,int j,int k){return i*L*L+j*L+k;}
static inline I magnitude(I x){return x<0?-x:x;}
static void split(const Tensor& p,Tensor& l,Tensor& r,int stride){
 for(int i=0;i<216;i+=6*stride)for(int j=0;j<stride;j++){
  int s=i+j;
  I a[6];for(int k=0;k<6;k++)a[k]=p.a[s+k*stride];
  for(int h=0;h<6;h++){
   l.a[s+h*stride]=a[0];r.a[s+(5-h)*stride]=a[5-h];
   for(int k=0;k<5-h;k++)a[k]=(a[k]+a[k+1])>>1;
  }
 }
}
struct Face{
 const I *angle;
 I l[3],v[3][L],low[3][8];
 I best,final_bound,tol;
 void branch(const Tensor& p,int depth){
  I m=*min_element(p.a,p.a+216);
  if(m>=best-tol)return;
  for(int i=0;i<216;i+=180)for(int j=0;j<=30;j+=30)for(int k=0;k<=5;k+=5)
      best=min(best,p.a[i+j+k]);
  if(m>=best-tol)return;
  if(depth>=21){final_bound=min(final_bound,m);return;}
  Tensor a,b;
  split(p,a,b,depth%3==0?36:depth%3==1?6:1);
  branch(a,depth+1);branch(b,depth+1);
 }
 I solve(int cuts[][2],const I *ranges){
  best=final_bound=numeric_limits<I>::max()/2;
  for(int k=0;k<3;k++)for(int x=0;x<8;x++)
    low[k][x]=*min_element(v[k]+x*6,v[k]+x*6+6);
  struct Row{int i,j,k;I b;}; Row q[512];int n=0;
  I least=best;int lead=0;
  for(int a=cuts[0][0];a<cuts[0][1];a++)
  for(int b=cuts[1][0];b<cuts[1][1];b++)
  for(int c=cuts[2][0];c<cuts[2][1];c++){
    int t=(a*8+b)*8+c;
    I h=low[0][a]+low[1][b]+low[2][c];
    for(int k=0;k<3;k++)h+=l[k]*ranges[6*t+2*k+(l[k]<0)];
    q[n]={a*6,b*6,c*6,h};
    if(h<least){least=h;lead=n;}
    n++;
  }
  swap(q[0],q[lead]);
  for(int u=0;u<n;u++)if(q[u].b<best-tol){
     auto r=q[u];
     Tensor p;int idx=0;
     for(int i=r.i;i<r.i+6;i++)for(int j=r.j;j<r.j+6;j++)for(int k=r.k;k<r.k+6;k++)
       p.a[idx++]=v[0][i]+v[1][j]+v[2][k]+l[0]*angle[key(i,j,k)]+l[1]*angle[key(j,k,i)]+l[2]*angle[key(k,i,j)];
     branch(p,0);
  }
  return min(best-tol,final_bound);
 }
};
// Verify doubled energy in units 2^-56. Input domains/indices come from verify.py.
extern "C" I verify_bound(const I *angle,const I *ranges,const I *contact,
   I pi,const I *outer,int rows,int types, const unsigned char *tags,const int *faces,
   const unsigned char *cuts,const char *pf,const char *pp,I tolerance,const unsigned char *ranks){
 if(rows<=0||rows%16||types<1||pi<0||pi>(1<<28)||tolerance<0||tolerance>(I(1)<<45))return invalid;
 int16_t factors[22*61];
 int32_t prices[22+60*3];
 memcpy(factors,pf,sizeof(factors));
 memcpy(prices,pp,sizeof(prices));
 if(ranks[0]!=0||ranks[7]!=61)return invalid; for(int k=0;k<D;k++)if(ranks[k+1]<=ranks[k]||ranks[k+1]-ranks[k]>22)return invalid;
 I gram[M][D]; Wide sum=0;
 int p=0;
 for(int i=0;i<N;i++)for(int j=i;j<N;j++){
   for(int k=0;k<D;k++){
      I t=0;
      for(int r=ranks[k];r<ranks[k+1];r++)t+=I(factors[r*N+i])*factors[r*N+j];
      if(i==j)sum-=Wide(t)*(1<<27);else gram[p][k]=t;
   }
   p+=i!=j;
 }
 for(int i=0;i<N;i++){
   I q=prices[i];
   if(magnitude(q)>unit/4)return invalid;
   sum-=4*Wide(q)*pi+8*magnitude(q);
 }
 for(int i=0;i<M;i++){
   unsigned t=tags[i];if(t>=unsigned(types))return invalid;
   int lo=cuts[2*i],hi=cuts[2*i+1];
   if(lo>=hi||hi>(t?rows/16:8))return invalid;
   I norm=0,loss=0;
   for(I z:gram[i]){norm+=magnitude(z);loss+=min(I(0),z);}
   if(norm>2*unit)return invalid;
   if(!t)continue;
   I best=numeric_limits<I>::max();
   auto q=outer+I(t)*rows*(D+1);
   for(int r=16*lo;r<16*hi;r++){
      auto row=q+r*(D+1);
      I test=unit*row[0];
      for(int k=0;k<D;k++)test+=gram[i][k]*row[k+1];
      best=min(best,test);
   }
   sum+=2*Wide(best+loss);
 }
 bool seen[60]={};
 for(int h=0;h<40;h++){
   Face f;f.angle=angle;f.tol=tolerance;
   I loss=0;int limits[3][2];
   for(int k=0;k<3;k++){
      int i=*faces++,e=*faces++,idx=*faces++;
      if(i<0||i>=N||e<0||e>=60||idx<0||idx>=M||tags[idx])return invalid;
      limits[k][0]=cuts[2*idx];limits[k][1]=cuts[2*idx+1];
      I sign=seen[e]?2:-2;seen[e]=true;
      f.l[k]=2*I(prices[i]);
      loss+=338*magnitude(f.l[k])+4*unit;
      for(I z:gram[idx])loss+=4*magnitude(z);
      I cost=0;
      for(int j=0;j<3;j++)cost+=magnitude(prices[N+3*e+j]);
      if(cost>unit/4)return invalid;
      loss+=4*cost;
      for(int j=0;j<L;j++){
        auto row=contact+j*11;
        I a=unit*row[0];
        for(int p=0;p<D;p++)a+=gram[idx][p]*row[1+p];
        for(int p=0;p<3;p++)a+=sign*I(prices[N+3*e+p])*row[8+p];
        f.v[k][j]=a;
      }
   }
   sum+=f.solve(limits,ranges)-loss;
 }
 if(sum<=0||sum>(Wide(1)<<76))return invalid;
 return I(sum/(1<<15));
}
