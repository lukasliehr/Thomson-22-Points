#include "state.h"
#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <cstring>
using namespace std;
using I=int64_t;
using Wide=__int128;
constexpr int N=22,D=7,M=231,L=72;
constexpr I unit=I(1)<<30,invalid=numeric_limits<I>::min();
struct Tensor{I a[216];};
static inline int pt(int i,int j,int k){return i*36+j*6+k;}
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
 int begin[3],end[3];
 const I *angle;
 I l[12],v[3][L],low[3][12];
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
 I solve(bool weak,const I *ranges){
  int spans[3]={weak?6:8,weak?12:8,weak?12:8};
  best=final_bound=numeric_limits<I>::max()/2;
  for(int k=0;k<3;k++)for(int x=0;x<spans[k];x++)
    low[k][x]=*min_element(v[k]+x*6,v[k]+x*6+6);
  struct Row{int i,j,k,t;I b;}; Row q[864];int n=0;
  I least=best;int lead=0;
  for(int a=begin[0];a<end[0];a++)
  for(int b=begin[1];b<end[1];b++)
  for(int c=begin[2];c<end[2];c++){
    int t=(a*spans[1]+b)*spans[2]+c+(weak?512:0);
    I h=low[0][a]+low[1][b]+low[2][c];
    for(int k=0;k<12;k++)h+=l[k]*ranges[24*t+2*k+(l[k]<0)];
    q[n]={a*6,b*6,c*6,t,h};
    if(h<least){least=h;lead=n;}
    n++;
  }
  swap(q[0],q[lead]);
  for(int u=0;u<n;u++)if(q[u].b<best-tol){
     auto r=q[u];
     Tensor p;int idx=0;
     const I *a=angle+2592*r.t;
     for(int i=r.i;i<r.i+6;i++)for(int j=r.j;j<r.j+6;j++)for(int k=r.k;k<r.k+6;k++,a+=12)
       {
           I b=v[0][i]+v[1][j]+v[2][k];
           for(int h=0;h<12;h++)b+=l[h]*a[h];
           p.a[idx++]=b;
       }
     branch(p,0);
  }
  return min(best-tol,final_bound);
 }
};
constexpr int ranks[]={0,12,17,22,25,28,32,36};
constexpr int A=120, V=A+231, ANG=V+3, SH=ANG+22;
constexpr I U26=1<<26;
constexpr int J=SH+5*60, D0=J+360;
static I bound_norm(const I *x){
    Wide s=0;for(int a=0;a<3;a++)s+=Wide(x[a])*x[a];
    I lo=0,hi=8*unit;
    while(lo<hi){
        I mid=(lo+hi)/2;
        if(Wide(mid)*mid<s)lo=mid+1;else hi=mid;
    }return hi;
}
extern "C" I verify(const I *angle,const I *ranges,const I *contact,I pi,
 const I *outer,const int32_t *offset,const I *adj,const I *ep,const I *norms,const I *ranges2,int wt,const unsigned char *bits,const int16_t *factors,const I *prices,I tolerance,Mask yes,Mask no,const unsigned char *cuts,int strongOnly){
 for(int i=0,k=0;i<231;i++)if(bits[i]){
    int a=cuts[2*i],b=cuts[2*i+1];
    if(k>=60||a>=b||a>7||(b>7&&b!=128))return invalid;
    if(a)no|=Mask(1)<<k;
    ++k;
 }
 if(yes&no)return INT64_MAX;
 Constraints pin(bits,yes,no);
 if(!pin.possible)return INT64_MAX;
 if(wt<0||wt>6||pi<0||pi>(1<<28)||tolerance<0||tolerance>(I(1)<<45))return invalid;
 // Bound is accumulated in units 2^-56 for doubled energy.
 int nb[N]={},dir[N][N]={},pair[N][N]={},d[N]={},edges=0;
 I gram[M][D];
 Wide sum=2*Wide(adj[0])*wt*(1<<16);
 for(int k=0;k<D0+60;k++)if(prices[k]<-4*unit || prices[k]>4*unit)return invalid;
 I tV=prices[V],lo=prices[V+1],hi=prices[V+2];
 if(tV<0||lo<0||hi<0||(strongOnly&&(tV||lo||hi)))return invalid;
 sum+=Wide(-5*tV+2*lo-12*hi)*(2*U26);
 for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++){
    pair[i][j]=pair[j][i]=k;
    if(bits[k]){
       if(bits[k]!=1||edges>=60)return invalid;
       nb[i]|=1<<j;nb[j]|=1<<i;d[i]++;d[j]++;
       dir[i][j]=2*edges;dir[j][i]=2*edges+1;edges++;
    }
    I norm=0;
    for(int l=0;l<D;l++){
       I t=0;
       for(int r=ranks[l];r<ranks[l+1];r++)t+=I(factors[r*N+i])*factors[r*N+j];
       norm+=magnitude(t);gram[k][l]=t;
    }
    if(norm>2*unit)return invalid;
 }
 if(edges!=60)return invalid;
 I yz[M][2]={};
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(nb[i]&(1<<j)){
    int a=nb[i]&nb[j];if(__builtin_popcount(unsigned(a))!=2)return invalid;
    int pos=pair[__builtin_ctz(a)][__builtin_ctz(a&(a-1))];
    if(bits[pos])return invalid;
    int e=dir[i][j]/2;
    if(prices[D0+e]<0||prices[D0+e]>unit/4)return invalid;
    for(int q=0;q<2;q++){
        yz[pos][q]+=bound_norm(prices+J+6*e+3*q);
        if(yz[pos][q]>unit)return invalid;
    }
 }
 for(int i=0;i<N;i++){
    if(d[i]<4||d[i]>8||magnitude(prices[ANG+i])>unit/4)return invalid;
    sum-=4*Wide(prices[ANG+i])*pi+8*magnitude(prices[ANG+i]);
 }
 for(int i=0;i<N*36;i++)sum-=Wide(factors[i])*factors[i]*(2*U26);
 for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++){
    int c=__builtin_popcount(unsigned(nb[i]&nb[j]));
    if(bits[k]){if(c!=2)return invalid;continue;}
    I loss=0;for(I z:gram[k])loss+=min(I(0),z);
    Wide best=Wide(1)<<90;
    for(int h=0;h<=c;h++){
        if(strongOnly?h!=0:!pin.allow(k,0,h))continue;
        int dom=4+c*(c+1)/2+h;
        int code=100*c+10*min(d[i],d[j])+max(d[i],d[j]);
        int off=offset[49*code+dom];
        if(off<=0)return invalid;
        const I *p=outer+dom*640*10;
        const I *b=norms+1280*(dom-4);
        I m=numeric_limits<I>::max();
        int a=0,beyond=32;
        I lb=cuts[2*k],ub=cuts[2*k+1];
        if(strongOnly){
            if(c>=2) ub=min(ub,I(95)); // .484375, safely above .47
            if(c>=1) lb=max(lb,ranges2[(dom-4)*67+66]);
        }
        auto last=ranges2+(dom-4)*67;
        while(a<32&&last[2*a]>ub)a++;
        while(beyond>0&&last[2*(beyond-1)+1]<lb)beyond--;
        if(a>=beyond)continue;
        p+=200*a;
        for(int t=20*a;t<20*beyond;t++){
            I v=unit*(*p++);
            for(int l=0;l<D;l++)v+=gram[k][l]*(*p++);
            p+=2; m=min(m,v+adj[640*off+t]*wt*(1<<16)-yz[k][0]*b[2*t]-yz[k][1]*b[2*t+1]);
        }
        best=min(best,Wide(m)+loss-Wide(prices[A+k])*h*U26);
    }
    if(best==(Wide(1)<<90))return INT64_MAX;
    sum+=2*Wide(best);
 }
 for(int i=0;i<N;i++){
    I best=numeric_limits<I>::max();
    for(int w=nb[i];;w=(w-1)&nb[i]){
        int s=nb[i]^w,r=__builtin_popcount(unsigned(w)),b=d[i]-r;
        bool ok=b>=4&&b<=7&&r<=b&&(b!=7||r<=1)&&(b!=6||r<=3);
        I v=tV*(b==4||b==7)+(hi-lo)*r;
        for(int u=w;ok&&u;u&=u-1){
            int j=__builtin_ctz(u);
            if((nb[j]&w)||d[j]==4){ok=false;break;}
            v+=prices[dir[i][j]];
            for(int l=s|(u&(u-1));l;l&=l-1)v+=prices[A+pair[j][__builtin_ctz(l)]];
        }
        if(ok&&(strongOnly?w==0:pin.ok(i,w)))best=min(best,v);
        if(!w)break;
    }
    if(best==numeric_limits<I>::max())return invalid;
    sum+=Wide(best)*(2*U26);
 }
 int seen[60]={};
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(nb[i]&(1<<j))
 for(int k=j+1;k<N;k++)if((nb[i]&nb[j])&(1<<k)){
    int g[3]={i,j,k},eid[3],pos[3],sign[3];
    for(int q=0;q<3;q++){
        int x=g[(q+1)%3],y=g[(q+2)%3];
        pos[q]=pair[x][y];eid[q]=dir[x][y]/2;
        sign[q]=seen[eid[q]]++?2:-2;
    }
    Wide best=Wide(1)<<100;
    for(int r=-1;r<3;r++){
        if(r>=0 && min(d[g[(r+1)%3]],d[g[(r+2)%3]])==4)continue;
        bool ok=true;
        for(int j0=0;j0<3;j0++){
            if(strongOnly&&r>=0)ok=false;
            if(!strongOnly&&j0==r&&!(pin.can[g[(j0+1)%3]]>>(g[(j0+2)%3])&1))ok=false;
            if(!strongOnly&&j0!=r&&(pin.used>>eid[j0]&1))ok=false;
        }
        if(!ok)continue;
        Face f;f.angle=angle;f.tol=tolerance;
        I loss=0;Wide value=0;
        for(int t=0;t<3;t++){
            int q=(t+max(r,0))%3;
            int idx=pos[q],id=eid[q],scale=sign[q];
            const I *share=prices+SH+5*id;
            I cost=0;
            for(int z=0;z<5;z++)cost+=magnitude(share[z]);
            if(cost>unit/4)return invalid;
            int side=g[(q+1)%3]<g[(q+2)%3]?1:-1;
            f.l[t]=2*prices[ANG+g[q]];
            if(r>=0) f.l[t]+=2*(t==0?1:-1)*prices[D0+eid[r]];
            const I *w=prices+J+6*id;
            f.l[3+3*t]=2*w[0]-scale*w[3];
            f.l[4+3*t]=side*(2*w[1]-scale*w[4]);
            f.l[5+3*t]=2*w[5]-scale*w[2];
            for(int id0=3+3*t;id0<6+3*t;id0++)loss+=810*magnitude(f.l[id0]);
            loss+=1100*magnitude(f.l[t])+4*unit;
            for(I z:gram[idx])loss+=4*magnitude(z);
            loss+=4*cost;
            int left=cuts[2*idx],right=min(8,int(cuts[2*idx+1]));
            f.begin[t]=left;f.end[t]=right;
            if(r>=0){
                if(t==0){if(left)return invalid;f.begin[t]=0;f.end[t]=6;}
                else{
                    f.begin[t]=max(0,(left-1)*12/7);
                    f.end[t]=((right-1)*12+6)/7;
                }
            }
            if(f.begin[t]>=f.end[t]){ok=false;break;}
            int len=r<0?48:(t?72:36),start=r<0?0:(t?84:48);
            if(r>=0){
                if(t==0)value+=Wide(scale*share[0]-prices[2*id]-prices[2*id+1])*U26;
                else value-=Wide(2*prices[A+idx])*U26;
            }
            for(int z=0;z<len;z++){
                const I *row=contact+(z+start)*12;
                I v=unit*row[0];
                for(int h=0;h<D;h++)v+=gram[idx][h]*row[h+1];
                for(int h=0;h<4;h++)v+=scale*share[h+1]*row[h+8];
                int l=g[(q+1)%3],h=g[(q+2)%3];
                int code=1200+10*min(d[l],d[h])+max(d[l],d[h]);
                f.v[t][z]=v+ep[156*code+z+start]*wt*(1<<16);
            }
        }
        if(!ok)continue;
        I mag=0;for(I z:f.l)mag+=magnitude(z);if(mag>6*unit)return invalid;
        value+=Wide(f.solve(r>=0,ranges))-loss;
        best=min(best,value);
    }
    if(best==(Wide(1)<<100))return INT64_MAX;
    sum+=best;
 }
 for(int n:seen)if(n!=2)return invalid;
 if(sum<=0||sum>(Wide(1)<<76))return invalid;
 return I(sum/(1<<15));
}

extern "C" int masks(const unsigned char*bits, Mask y, Mask n, Mask*o){
 Constraints pin(bits,y,n);o[0]=pin.used;o[1]=pin.free;
 return int(pin.possible);
}
