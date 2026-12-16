#include "state.h"
#include <cstring>
// L-BFGS proposal on a relaxation with consistency prices for the contact stars.
#include <cstdint>
#include <cstdlib>
#include <array>
#include <vector>
#include <algorithm>
#include <cmath>
#include <numeric>
#include <random>
#include <iostream>
#include <cassert>
#include <bit>
using namespace std;
namespace{
constexpr int K=7,N=22,P=231,R=36,S=R*N,grid=64,history=22;
#ifndef FC_GRID
#define FC_GRID 9
#endif
constexpr int T=FC_GRID,U=T*T*T,Z0=S+120+P+3,Z1=Z0+N,TY=5,J=Z1+TY*60,D0=J+360,L=D0+60;
constexpr int r[]={0,12,17,22,25,28,32,36};
using arr=array<double,L>;
constexpr double stopping=-.017;
struct Node {
    double x[K+3];
    double eval(const double *a)const{
        double y=x[0];for(int j=0;j<K;j++)y+=x[j+1]*a[j];return y;
    }
};
struct Pair{
    Node t[grid];
    void make(double a,double b){
        for(int p=0;p<grid;p++){
            double s=a+(b-a)*p/(grid-1);auto &x=t[p].x;
            x[8]=sqrt(2+2*s);x[9]=sqrt(2-2*s);x[0]=-1/sqrt(2-2*s);
            x[1]=2*s;x[2]=3*s*s-1;
            for(int j=2;j<K;++j)x[j+1]=((2*j+1)*s*x[j]-j*x[j-1])/(j+1);
        }
    }
    int w,h;
};
// Smooth the maximum by quadratic regularization of a probability vector.
static double soft(int n,double *y,double mu,double &bound){
    auto start=max_element(y,y+n);double m=*start;bound+=m;
    double shift=m-mu;
    for(int it=0;it<10;it++){
        double sum=0;int count=0;
        for(int i=0;i<n;++i){ count+=(y[i]>shift);sum+=max(0.,y[i]-shift); }
        if(it&&abs(sum-mu)<mu*1e-8)break;
        shift+=(sum-mu)/max(1,count);
    }
    double v=0;
    for(int i=0;i<n;++i){
        double s=max(0.,y[i]-shift)/mu;
        v+=s*(y[i]-mu*.5*s);y[i]=s;
    }
    return v;
}
struct Sample {int code;double x[12];};
struct Face { Sample nodes[192];int n;
 int i[3],e[3],p[3],sg[3],allow[4];
};
struct Edge{int ix,p1,p2,can;};
struct Star {int d,r;vector<int> subtract;};
struct Model{
    vector<Pair> regions[P];vector<Star> states[N];
    int pr[N][N]{},edge[N][N]{};
    double scale[L],mu;
    arr best;
    double record=0;
    int a[N]{};
    int opp[60];double roots[120];
    double tx[P][2],gx[P][2];
    double direc[4][3][3][U];
    Face faces[40];Edge edges[60];
    double th[4][3][U],phi[3][T][TY],prods[3][T];
    Node ab[3][T];
    void table(const Constraints &pin){
        int cnt=0,occ[60]={};
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(a[i]&(1<<j))for(int k=j+1;k<N;k++)if((a[i]&a[j])&(1<<k)){
            assert(cnt<40);
            auto &f=faces[cnt++];f.n=0;f.i[0]=i;f.i[1]=j;f.i[2]=k;f.allow[0]=true;
            for(int j=0;j<3;j++){
                int v=f.i[(j+1)%3],w=f.i[(j+2)%3];
                int h=f.e[j]=(pr[v][w]-S)/2;
                int mask=a[v]&a[w];opp[h]=edge[__builtin_ctz(mask)][__builtin_ctz(mask&(mask-1))];f.p[j]=edge[v][w];f.sg[j]=occ[h]++ ? -1:1;
                f.allow[j+1]=edges[h].can=__builtin_popcount(a[v])>4&&__builtin_popcount(a[w])>4;
                edges[h].ix=f.p[j];edges[h].p1=pr[v][w];edges[h].p2=pr[w][v];
                f.allow[j+1]=!strongOnly&&(pin.can[v]>>w&1);
            }
            for(int j=0;j<3;j++)if(!strongOnly&&(pin.used>>f.e[j]&1)){
                for(int u=0;u<4;u++)f.allow[u]=u==j+1;
            }
        }
        assert(cnt==40); for(int n:occ)assert(n==2);
        static bool ready=false;
        if(ready)return;
        ready=true;
        double lo[3]={.475,.334978,.515},hi[3]={.795,.475,.795};
        for(int t=0;t<3;t++)for(int p=0;p<T;p++){
            double z=prods[t][p]=lo[t]+(hi[t]-lo[t])*p/(T-1);
            auto &x=ab[t][p].x;x[0]=-1/sqrt(2-2*z);
            x[1]=2*z;x[2]=3*z*z-1;
            for(int j=2;j<K;++j)x[j+1]=((2*j+1)*z*x[j]-j*x[j-1])/(j+1);
            auto &v=phi[t][p];double y=(z-.565)/.23;
            v[0]=t==1;v[1]=y;v[2]=2*y*y-1;v[3]=y*(4*y*y-3);v[4]=2*v[2]*v[2]-1;
        }
        for(int r=0;r<4;r++)for(int q=0;q<3;q++){
            int u=(q+1)%3,v=(q+2)%3;
            for(int h=0;h<U;h++){
                double x[3];int idx[3]={h/(T*T),h/T%T,h%T};
                for(int j=0;j<3;j++)x[j]=prods[r==0?0:(r==j+1?1:2)][idx[j]];
                auto *d=direc[r][q];
                d[0][h]=(x[u]+x[v])/sqrt(2+2*x[q]);d[1][h]=(x[v]-x[u])/sqrt(2-2*x[q]);
                d[2][h]=sqrt(max(0.,1-d[0][h]*d[0][h]-d[1][h]*d[1][h]));
                th[r][q][h]=acos((x[q]-x[u]*x[v])/sqrt((1-x[u]*x[u])*(1-x[v]*x[v])));
            }
        }
    }
    bool refresh;
    int stride,keep;
    double *stat;
    double *obs;
    const unsigned char *cuts;
    bool strongOnly;
    double cellval[4][3][T];
    void facet(Face &f, double fx[60][3][T], double bx[60][3][T], const arr &F, arr &g, double &bound, double &value){
        double y[192];
        double mx=-1e30;
        double l0=F[Z0+f.i[0]],l1=F[Z0+f.i[1]],l2=F[Z0+f.i[2]];
        double w[3][3];
        for(int j=0;j<3;j++){
            auto z=F.data()+J+6*f.e[j];int side=f.i[(j+1)%3]<f.i[(j+2)%3]?1:-1;
            w[j][0]=z[0]+f.sg[j]*z[3];
            w[j][1]=side*(z[1]+f.sg[j]*z[4]);
            w[j][2]=f.sg[j]*z[2]+z[5];
        }
        double lp[4][3];
        for(int r=0;r<4;r++)if(f.allow[r]){
            auto l=lp[r];l[0]=l0;l[1]=l1;l[2]=l2;
            if(r>0)for(int j=0;j<3;j++)l[j]+=(r==j+1?1:-1)*F[D0+f.e[r-1]];
            auto &u=cellval[r];
            for(int j=0;j<3;j++){
                int t=r==0?0:(r==j+1?1:2);
                auto &e=edges[f.e[j]];
                double ht=t==1?.5*(F[e.p1]+F[e.p2]):t==2?F[S+120+e.ix]:0.;
                for(int k=0;k<T;k++){
                    double tr=0;
                    for(int h=0;h<TY;h++)tr+=F[Z1+TY*f.e[j]+h]*phi[t][k][h];
                    u[j][k]=.5*fx[f.e[j]][t][k]+f.sg[j]*tr+ht;
                }
            }
        }
        if(refresh){
            struct Cand{int h;double v;};
            static Cand list[40960];
            static unsigned marked[4*U],tag;
            ++tag;
            if(!tag){memset(marked,0,sizeof(marked));++tag;}
            int n=0;
            int lo[4][3]={},hi[4][3]={};
            for(int r=0;r<4;r++)if(f.allow[r])for(int j=0;j<3;j++){
                int k=f.p[j],a=cuts[2*k],b=cuts[2*k+1];
                int ty=r==0?0:(j==r-1?1:2);
                for(int s=0;s<T;s++){
                    if(a && prods[ty][s]<.475+.04*a-1.e-9)lo[r][j]=s+1;
                    if(prods[ty][s]<=.475+.04*b+1.e-9)hi[r][j]=s;
                }
            }
            auto add=[&](int r,int i,int j,int k){
                if(i<lo[r][0]||j<lo[r][1]||k<lo[r][2]||i>hi[r][0]||j>hi[r][1]||k>hi[r][2])return;
                int p=(i*T+j)*T+k,h=p+r*U;
                if(marked[h]==tag)return;
                marked[h]=tag;
                auto &u=cellval[r];double v=u[0][i]+u[1][j]+u[2][k];
                for(int t=0;t<3;t++){
                    v-=lp[r][t]*th[r][t][p];
                    for(int a=0;a<3;a++)v-=w[t][a]*direc[r][t][a][p];
                }
                list[n++]={h,v};
            };
            auto top=[&](int m){
                if(n>m){
                    nth_element(list,list+m,list+n,[](const Cand &a,const Cand &b){return a.v>b.v;});n=m;
                }
            };
            int gap=(T-1)/8;
            for(int r=0;r<4;r++)if(f.allow[r])for(int i=0;i<T;i+=gap)for(int j=0;j<T;j+=gap)for(int k=0;k<T;k+=gap)add(r,i,j,k);
            for(int i=0;i<f.n;i++){int q=f.nodes[i].code;add(q/U,(q/U==0?q:q%U)/(T*T),q/T%T,q%T);}
            for(int d=gap/2;d>=stride;d/=2){
                top(76);int size=n;
                for(int h=0;h<size;h++){
                    auto x=list[h].h;
                    for(int i=-d;i<=d;i+=d)for(int j=-d;j<=d;j+=d)for(int k=-d;k<=d;k+=d)
                     add(x/U,x/(T*T)%T+i,x/T%T+j,x%T+k);
                }
            }
            top(keep);f.n=n;
            for(int j=0;j<n;j++){
                int code=list[j].h;auto &c=f.nodes[j];c.code=code;int r=code/U,h=code%U;
                for(int t=0;t<3;t++){c.x[t]=th[r][t][h];for(int d=0;d<3;d++)c.x[3+t*3+d]=direc[r][t][d][h];}
            }
        }
        for(int h=0;h<f.n;h++){
            auto &c=f.nodes[h];int ix=c.code,r=ix/U;auto &u=cellval[r];
            double v=u[0][ix/(T*T)%T]+u[1][ix/T%T]+u[2][ix%T];
            for(int t=0;t<3;t++){
                v-=lp[r][t]*c.x[t];
                for(int a=0;a<3;a++)v-=w[t][a]*c.x[3+t*3+a];
            }
            y[h]=v;mx=max(mx,v);
        }
        bound+=mx;
        double shift=mx-mu; int ix[192],tot=0;
        for(int j=0;j<f.n;j++)if(y[j]>shift)ix[tot++]=j;
        for(int it=0;it<32;it++){
          double sum=0; int n=0;
          for(int j=0;j<tot;j++)if(y[ix[j]]>shift){ix[n++]=ix[j];sum+=y[ix[j]]-shift;}
          if(abs(sum-mu)<mu*1e-8)break;
          shift+=(sum-mu)/max(1,n);tot=n;
        }
        for(int h=0;h<tot;h++){
            int id=ix[h],code=f.nodes[id].code,j=code%U,r=code/U,idx[3]={j/(T*T),j/T%T,j%T};
            double wt=max(0.,(y[id]-shift)/mu);value+=wt*(y[id]-.5*mu*wt);
            for(int l=0;l<3;l++){
                int t=r==0?0:(r==l+1?1:2);
                auto &e=edges[f.e[l]];
                if(t==1){if(stat)stat[f.e[l]]+=.5*wt;g[e.p1]+=.5*wt;g[e.p2]+=.5*wt;}
                if(t==2)g[S+120+e.ix]+=wt;
                bx[f.e[l]][t][idx[l]]+=.5*wt;
                g[Z0+f.i[l]]-=wt*th[r][l][j];
                if(r)g[D0+f.e[r-1]]+=wt*th[r][l][j]*(r==l+1?-1:1);
                int side=f.i[(l+1)%3]<f.i[(l+2)%3]?1:-1;
                for(int d=0;d<3;d++){
                    double a=wt*direc[r][l][d][j]*(d==1?side:d==2?f.sg[l]:1);
                    g[J+6*f.e[l]+d]-=a;g[J+6*f.e[l]+3+d]-=a*f.sg[l];
                }
                for(int q=0;q<TY;q++)g[Z1+TY*f.e[l]+q]+=wt*f.sg[l]*phi[t][idx[l]][q];
            }
        }
    }
    double adjust[60][3][T];
    double base,stop;
    void init(const unsigned char*bits,const double *poly,double wt,const Constraints &pin){
        int count=0;
        for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++){
            edge[i][j]=edge[j][i]=k;
            if(bits[k]){
                a[i]|=1<<j;a[j]|=1<<i;
                pr[i][j]=S+count++;pr[j][i]=S+count++;
            }
        }
        assert(count==120); table(pin);
        for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++){
            int c=popcount(unsigned(a[i]&a[j]));
            bool can=min(popcount(unsigned(a[i])),popcount(unsigned(a[j])))>4;
            int di=__builtin_popcount(a[i]),dj=__builtin_popcount(a[j]);
            int id=1000*bits[k]+100*c+10*min(di,dj)+max(di,dj);
            auto addp=[&](double z){double v=0;for(int r=9;r>=0;r--)v=v*z+poly[16*id+r];return v*wt;};
            if(bits[k]){
                int e=(pr[i][j]-S)/2;
                for(int l=0;l<3;l++)for(int j=0;j<T;j++)adjust[e][l][j]=addp(prods[l][j]);
            }
            auto add=[&](int w,int h,double lo,double hi){
                if(strongOnly ? h!=0: !pin.allow(k,w,h))return;
                if(strongOnly){
                    if(c>=2)hi=.47;
                    if(c>0)lo=2*c*.475*.475/(1+(c-1)*.795)-1;
                }
                lo=max(lo,cuts[2*k]/64.-1.);
                hi=min(hi,cuts[2*k+1]/64.-1.);
                if(hi<lo)return;
                Pair t;t.w=w;t.h=h;t.make(lo,hi);for(auto &u:t.t)u.x[0]-=addp(u.x[1]*.5);regions[k].push_back(t);
            };
            constexpr double t=.475,b=.795,l=.334978;
            if(!bits[k]) for(int h=0;h<=c;h++){
                int y=c-h;
                double z=y*t+h*l;
                double low=c?max(2*y*t*t/(1+(y-1)*b)-1,2*z*z/(c*(1+(c-1)*b))-1):-1;
                add(0,h,low,y==0?.115:y==1?.435:t);
            }
        }
        for(int i=0;i<N;i++){
            int allow=0;
            for(int b=a[i];b;b&=b-1){int j=__builtin_ctz(b);if(__builtin_popcount(a[j])>4)allow|=1<<j;}
            for(int w=allow;;w=(w-1)&allow){
                int s=a[i]^w,d=__builtin_popcount(s),r=__builtin_popcount(w);
                bool ok=d>=4&&d<=7&&r<=d&&(d!=7||r<=1)&&(d!=6||r<=3);
                for(int b=w;b;b&=b-1)ok&=!(a[__builtin_ctz(b)]&w);
                if(ok&&(strongOnly? w==0:pin.ok(i,w))){
                    Star t; t.d=d;t.r=r;
                    for(int b=w;b;b&=b-1){
                        int j=__builtin_ctz(b);t.subtract.push_back(pr[i][j]);
                        for(int u=s|(b&(b-1));u;u&=u-1)t.subtract.push_back(S+120+edge[j][__builtin_ctz(u)]);
                    }
                    states[i].push_back(t);
                }
                if(!w)break;
            }
            assert(states[i].size()>0&&states[i].size()<200);
        }
    }
    double eval(const arr& x,arr &g){
        arr F;
        double value=base;
        for(int k=0;k<L;k++)F[k]=scale[k]*x[k];
        for(int k=0;k<S;k++){g[k]=2*F[k];value+=F[k]*F[k];}
        for(int k=S;k<L;k++)g[k]=0.;
        if(strongOnly){F[Z0-3]=F[Z0-2]=F[Z0-1]=0;}
        for(int j=Z0-3;j<Z0;j++)F[j]*=F[j];
        value+=F[Z0-3]*5-2*F[Z0-2]+12*F[Z0-1];
        g[Z0-3]=5;g[Z0-2]=strongOnly?0:-2;g[Z0-1]=12;
        for(int k=0;k<N;k++){value+=2*M_PI*F[Z0+k];g[Z0+k]=2*M_PI;}
        for(int i=D0;i<L;i++)F[i]*=F[i];
        memset(tx,0,sizeof(tx));memset(gx,0,sizeof(gx));
        for(int i=0;i<120;i++){
            int u=J+3*i;
            roots[i]=sqrt(1e-14+F[u]*F[u]+F[u+1]*F[u+1]+F[u+2]*F[u+2]);
            tx[opp[i/2]][i%2]+=roots[i];
        }
        double bound=value;
        double fx[60][3][T],bx[60][3][T]={};
        for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++)if(a[i]&(1<<j)){
            int e=(pr[i][j]-S)/2;
            double coef[K];
            for(int l=0;l<K;l++){
                double s=0;for(int t=r[l];t<r[l+1];t++)s+=F[N*t+i]*F[N*t+j];coef[l]=s;
            }
            for(int t=0;t<3;t++)for(int q=0;q<T;q++)fx[e][t][q]=ab[t][q].eval(coef)-adjust[e][t][q];
        }
        for(auto&f:faces)facet(f,fx,bx,F,g,bound,value);
        for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++){
            double coef[K],grad[K]={},val[grid*12];
            if(a[i]&(1<<j)){
                int e=(pr[i][j]-S)/2;
                for(int t=0;t<3;t++)for(int k=0;k<T;k++){
                    double wt=bx[e][t][k]; if(obs && wt>0){auto s=obs+3*edges[e].ix;double a=prods[t][k];s[0]+=wt;s[1]+=wt*a;s[2]+=wt*a*a;} if(wt>0)
                    for(int l=0;l<K;l++)grad[l]+=wt*ab[t][k].x[l+1];
                }
            }else{
            for(int l=0;l<K;l++){
                double s=0;for(int t=r[l];t<r[l+1];++t)s+=F[N*t+i]*F[N*t+j];coef[l]=s;
            }
            int q=0;
            for(auto &cell:regions[k]){
                double extra=cell.h*F[S+120+k]+(cell.w?F[pr[i][j]]+F[pr[j][i]]:0.);
                for(auto &node:cell.t)val[q++]=extra+node.eval(coef)+tx[k][0]*node.x[8]+tx[k][1]*node.x[9];
            }
            value+=soft(q,val,mu,bound);q=0;
            for(auto &cell:regions[k]){
                double total=0;
                for(auto &node:cell.t){
                    double s=val[q++];if(s<=0)continue;total+=s;
                    if(obs){double a=node.x[1]/2;obs[3*k]+=s;obs[3*k+1]+=a*s;obs[3*k+2]+=a*a*s;}
                    for(int l=0;l<K;l++)grad[l]+=s*node.x[l+1];gx[k][0]+=s*node.x[8];gx[k][1]+=s*node.x[9];
                }
                if(cell.w){g[pr[i][j]]+=total;g[pr[j][i]]+=total;}
                g[S+120+k]+=total*cell.h;
            }
            }
            for(int l=0;l<K;l++)for(int t=r[l];t<r[l+1];t++){
                g[N*t+i]+=grad[l]*F[N*t+j];g[N*t+j]+=grad[l]*F[N*t+i];
            }
        }
        for(int i=0;i<N;i++){
            double val[200];int q=0;
            for(auto &t:states[i]){
                double s=(F[Z0-2]-F[Z0-1])*t.r-F[Z0-3]*(t.d==4||t.d==7);
                for(auto j:t.subtract)s-=F[j];val[q++]=s;
            }
            value+=soft(q,val,mu,bound);q=0;
            for(auto &t:states[i]){
                double s=val[q++];if(s<=0)continue;
                g[Z0-3]-=s*(t.d==4||t.d==7);g[Z0-2]+=s*t.r;g[Z0-1]-=s*t.r;
                for(auto j:t.subtract)g[j]-=s;
            }
        }
        for(int i=D0;i<L;i++)g[i]*=2*scale[i]*x[i];
        for(int i=0;i<120;i++){
            double c=gx[opp[i/2]][i%2]/roots[i];
            for(int j=J+3*i;j<J+3*i+3;j++)g[j]+=c*F[j];
        }
        if(refresh&&stride==1&&bound<record){record=bound;best=F;}refresh=false;
        for(int j=Z0-3;j<Z0;j++)g[j]=strongOnly?0.:g[j]*2*scale[j]*x[j];
        for(int k=0;k<L;k++)g[k]*=scale[k];
        return value;
    }
};
double dot(const arr& a, const arr& b){
    return inner_product(a.begin(),a.end(),b.begin(),0.);
}
struct Step{ arr s,y; double rho,a; };
int lbfgs(Model &m,arr&x,int maxit){
   constexpr int h=history;
   Step pairs[h];
   double rate=.00007;
   arr g,u,y,w;
   double v=m.eval(x,g);
   int begin=0,end=0,n=1;
   for(int it=0;it<maxit;++it){
       if(m.record<m.stop)break;
       u=g;
       for(int t=end;t>begin;--t){
           auto &p=pairs[(t-1)%h];
           p.a=dot(p.s,u)*p.rho;
           for(int i=0;i<L;++i)u[i]-=p.a*p.y[i];
       }
       for(double &s:u)s*=rate;
       for(int t=begin;t<end;++t){
           auto &p=pairs[t%h];
           double a=p.a-dot(p.y,u)*p.rho;
           for(int i=0;i<L;++i)u[i]+=p.s[i]*a;
       }
       double dn=dot(u,g),step=1.;
       double q=0;
       for(int j=0;j<20;++j){
           for(int i=0;i<L;++i)y[i]=x[i]-step*u[i];
           q=m.eval(y,w);++n;
           if(q<=v-.0001*step*dn)break;
           step*=max(.05,.5*step*dn/(q-v+step*dn));
       }
       Step &p=pairs[end%h];if(end-begin>=h)begin++;
       for(int i=0;i<L;++i){
          p.s[i]=y[i]-x[i];p.y[i]=w[i]-g[i];
       }
       double a=dot(p.s,p.y);
       if(a>1.e-16){
          p.rho=1./a;end++;rate=a/dot(p.y,p.y);
       }
       x=y;g=w;v=q;
   }
   return n;
}
}
extern "C" double mix(const unsigned char *bits,double* out,int a,int b,int c,double p,int seed,const double *poly,double B,double wt,double threshold,Mask yes,Mask no,double *stats,double *obs,const unsigned char *cuts,int strongOnly){
    for(int i=0,k=0;i<231;i++)if(bits[i]){
        if(cuts[2*i])no|=Mask(1)<<k;
        ++k;
    }
    if(yes&no)return 100;
    Constraints pin(bits,yes,no); if(!strongOnly&&!pin.possible)return 100;
    static Model m; for(auto &a:m.regions)a.clear();for(auto &a:m.states)a.clear();memset(m.a,0,sizeof(m.a)); arr x{};m.cuts=cuts;m.strongOnly=strongOnly;m.obs=nullptr;m.init(bits,poly,wt,pin);m.base=185.28753615-wt*B;m.stop=-threshold;
    m.record=1e9;
    mt19937 rng(seed);normal_distribution<double> z;
    double avg[]={.57,.47,.365,.267,.160,.073,.028};
    double width[]={.062,.035,.038,.025,.009,.006,.003};
    for(int l=0;l<K;l++)for(int k=r[l];k<r[l+1];k++)for(int i=k*N;i<(k+1)*N;i++){
      double s=k==r[l]?.12/avg[l]:1.;
      m.scale[i]=s;
      x[i]=(k==r[l]?avg[l]:z(rng)*width[l])/s;
    }
    for(int k=S;k<L;k++)m.scale[k]=p;
    for(int k=Z0-3;k<Z0;k++){m.scale[k]=.8;x[k]=.012;}
    for(int k=Z0;k<Z1;k++)m.scale[k]=.080;
    for(int k=Z1;k<L;k++)m.scale[k]=.070;
    for(int k=J;k<D0;k++)m.scale[k]=p*.26;
    for(int k=D0;k<L;k++){m.scale[k]=.26;x[k]=.37;}
    for(int i=0;i<60;i++)x[J+6*i]=x[J+6*i+5]=.075;
    if(seed<=0)for(int k=0;k<(seed==0?Z0:seed==-2?J:L);k++)x[k]=((k>=Z0-3&&k<Z0)||k>=D0?sqrt(max(0.,out[k])):out[k])/m.scale[k];
    m.stat=nullptr;m.obs=nullptr;
    for(int k=0;k<231;k++)if(!bits[k]&&m.regions[k].empty())return 100;
    auto run=[&](double mu,int nit,int interval,int stride,int keep){
        m.mu=mu;m.stride=stride;m.keep=keep;
        for(int i=0;i<nit;i+=interval){
            m.refresh=true;lbfgs(m,x,min(interval,nit-i));
            if(m.record<m.stop)break;
        }
    };
    run(.00085,a,34,2,160);
    run(.00022,b,24,1,152);
    run(.000029,c,28,1,140);
    arr grad;m.stride=1;m.keep=96;m.refresh=true;m.mu=.00005;m.eval(x,grad);
    if(stats){
        for(int k=0;k<L;k++)x[k]=((k>=Z0-3&&k<Z0)||k>=D0?sqrt(max(0.,m.best[k])):m.best[k])/m.scale[k];
        m.stat=stats;fill(stats,stats+60,0.);m.obs=obs;fill(obs,obs+3*231,0.);
        m.refresh=true;m.mu=.000022;m.eval(x,grad);
    }
    copy(m.best.begin(),m.best.end(),out);
    return -m.record;
}
