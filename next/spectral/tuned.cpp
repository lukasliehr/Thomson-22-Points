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
#ifndef KORD
#define KORD 7
#endif
constexpr int K=KORD,N=22,P=231,R=36+(K-7)*3,S=R*N,grid=32,history=19;
constexpr int B0=S+120+P,B1=B0+360,OP=B1+240,B2=OP+60,GAM=B2+60,BET=GAM+60,CUT=BET+120,HL=CUT+60,L=HL+4;
constexpr int r[]={0,12,17,22,25,28,32,36,39,42};
using arr=array<double,L>;
constexpr double stopping=-.0038;
struct Node {
    double x[K+1];
    double eval(const double *a)const{
        double y=x[0];for(int j=0;j<K;j++)y+=x[j+1]*a[j];return y;
    }
};
struct Pair{
    Node t[grid];
    alignas(64) double cols[K+2][grid];
    inline void apply(const double *a, double extra,double charge,double *y) const{
      for(int p=0;p<grid;p++){
        double v=cols[0][p]+charge*cols[K+1][p]+extra;
        for(int j=0;j<K;j++)v+=a[j]*cols[j+1][p];
        y[p]=v;
      }
    }
    void make(double a,double b,const double *poly,double wt){
        for(int p=0;p<grid;p++){
            double s=a+(b-a)*p/(grid-1);auto &x=t[p].x;
            double y=0;for(int z=9;z>=0;z--)y=y*s+poly[z];x[0]=-1/sqrt(2-2*s);cols[K+1][p]=-y;
            x[1]=2*s;x[2]=3*s*s-1;
            for(int j=2;j<K;++j)x[j+1]=((2*j+1)*s*x[j]-j*x[j-1])/(j+1);for(int j=0;j<=K;j++)cols[j][p]=x[j];
        }
    }
    int w,h,bn[2]={},key[2]={},side[2]={},no=0,opp[2]={};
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
struct Star {int d,r;vector<int> subtract;};
struct Model{
    vector<Pair> regions[P];vector<Star> states[N];
    int extra[60][4],count[60]={};
    int pr[N][N]{},edge[N][N]{};
    int eid(int i,int j){return (std::min(pr[i][j],pr[j][i])-S)/2;}
    int u1(int i,int j){return B0+pr[i][j]-S;}
    int u2(int i,int j){return B0+120+pr[i][j]-S;}
    int link(int i,int j,int k){return B0+240+std::min(pr[j][k],pr[k][j])-S+(__builtin_ctz(a[j]&a[k])!=i);}
    int sid(int i,int j,int h){return h==1?u1(i,j):u2(i,j);}
    double scale[L],mu;
    arr best;
    double record=0;
    int a[N]{};
    double base;void init(const unsigned char*bits, const double*poly,double wt){
        int count=0;
        for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++){
            edge[i][j]=edge[j][i]=k;
            if(bits[k]){
                a[i]|=1<<j;a[j]|=1<<i;
                pr[i][j]=S+count++;pr[j][i]=S+count++;
            }
        }
        assert(count==120);
        for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++){
            int c=popcount(unsigned(a[i]&a[j]));
            bool can=min(popcount(unsigned(a[i])),popcount(unsigned(a[j])))>4;
            auto add=[&](int w,int h,double lo,double hi){
                Pair t;t.w=w;t.h=h;int di=__builtin_popcount(a[i]),dj=__builtin_popcount(a[j]);
                int label=1000*bits[k]+100*c+10*min(di,dj)+max(di,dj);
                t.make(lo,hi,poly+16*label,wt);regions[k].push_back(t);
            };
            constexpr double t=.475,b=.795,l=.334978;
            if(bits[k]){
                assert(c==2);add(0,0,t,b);
                int y=a[i]&a[j];int opp[2]={__builtin_ctz(y),__builtin_ctz(y&(y-1))};
                for(int p=0;p<3;p++)for(int q=0;q<3;q++){
                  if(!p&&!q)continue;
                  int h=(p!=0)+(q!=0);
                  add(0,h,h==1?.515:.626,b);auto &z=regions[k].back();
                  int l=0;
                  if(p){int v=p==1?i:j;z.side[l]=(__builtin_ctz(a[v]&a[opp[0]])!=(p==1?j:i));z.bn[l]=eid(v,opp[0]);z.key[l++]=4*eid(i,j)+p-1;}
                  if(q){int v=q==1?i:j;z.side[l]=(__builtin_ctz(a[v]&a[opp[1]])!=(q==1?j:i));z.bn[l]=eid(v,opp[1]);z.key[l++]=4*eid(i,j)+2+q-1;}
                }
                if(can)add(1,0,l,t);
            }else for(int h=0;h<=c;h++){
                int y=c-h;
                double z=y*t+h*l;
                double low=c?max(2*y*t*t/(1+(y-1)*b)-1,2*z*z/(c*(1+(c-1)*b))-1):-1;
                assert(c<=4);
                add(0,h,low,y==0?.115:y==1?.435:t);
                if(y>=2){
                    int common=a[i]&a[j],ns=0,X[6],Y[6];
                    for(int u=common;u;u&=u-1){
                       int v=__builtin_ctz(u);
                       for(int d=(u&(u-1))&a[v];d;d&=d-1){
                        X[ns]=v;Y[ns]=__builtin_ctz(d);ns++;
                       }
                    }
                    Pair proto=regions[k].back();
                    for(int l=0;l<ns;l++){
                      Pair z=proto;z.no=1;z.opp[0]=eid(X[l],Y[l]);
                      regions[k].push_back(z);
                      if(y>=4)for(int w=0;w<l;w++){
                       if(X[l]==X[w]||X[l]==Y[w]||Y[l]==X[w]||Y[l]==Y[w])continue;
                       Pair z2=z;z2.no=2;z2.opp[1]=eid(X[w],Y[w]);regions[k].push_back(z2);
                      }
                    }
                }
            }
        }
        for(int i=0;i<N;i++){
            if(i==0)for(int u=0;u<N;u++)for(int v=u+1;v<N;v++)if(a[u]&(1<<v)){
              int y=a[u]&a[v],t=0;
              for(;y;y&=y-1)for(int j:{u,v}){
                int f=eid(j,__builtin_ctz(y));
                extra[f][this->count[f]++]=4*eid(u,v)+t++;
              }
            }
            int allow=0;
            for(int b=a[i];b;b&=b-1){int j=__builtin_ctz(b);if(__builtin_popcount(a[j])>4)allow|=1<<j;}
            for(int w=allow;;w=(w-1)&allow){
                int s=a[i]^w,d=__builtin_popcount(s),r=__builtin_popcount(w);
                bool ok=d>=4&&d<=7&&r<=d&&(d!=7||r<=1)&&(d!=6||r<=3);
                for(int b=w;b;b&=b-1)ok&=!(a[__builtin_ctz(b)]&w);
                if(ok){
                    Star t;t.d=d;t.r=r;
                    int lost[22]={};
                    for(int b=w;b;b&=b-1){
                        int j=__builtin_ctz(b);t.subtract.push_back(pr[i][j]);
                        for(int u=s|(b&(b-1));u;u&=u-1)t.subtract.push_back(S+120+edge[j][__builtin_ctz(u)]);
                        for(int h=a[j]&a[i];h;h&=h-1)lost[__builtin_ctz(h)]++;
                    }
                    int xs[10],ys[10],nc=0;
                    for(int y=allow&s;y;y&=y-1){
                      int u=__builtin_ctz(y);
                      for(int z=(y&(y-1))&a[u];z;z&=z-1){
                        int v=__builtin_ctz(z);
                        xs[nc]=u;ys[nc]=v;nc++;
                      }
                    }
                    for(int mask=0;mask<(1<<nc);mask++){
                     int q=r+__builtin_popcount(mask);
                     if(q>d||(d==7&&q>1)||(d==6&&q>3)||(d==5&&q>3))continue;
                     Star z=t;
                     int h[22];std::copy(lost,lost+22,h);
                     for(int u=mask;u;u&=u-1){
                       int p=__builtin_ctz(u),j=xs[p],k=ys[p];
                       z.subtract.push_back(link(i,j,k));
                       h[j]++;h[k]++;
                     }
                     for(int u=s;u;u&=u-1){
                       int j=__builtin_ctz(u);
                       if(h[j])z.subtract.push_back(sid(i,j,h[j]));
                     }
                     states[i].push_back(z);
                    }
                }
                if(!w)break;
            }
            assert(states[i].size()>0&&states[i].size()<4096);
        }
    }
    double eval(const arr& x,arr &g){
        arr F;
        double value=185.28753615;
        for(int k=0;k<L;k++)F[k]=scale[k]*x[k];
        for(int k=0;k<S;k++){g[k]=2*F[k];value+=F[k]*F[k];}
        for(int k=S;k<L;k++)g[k]=0.;
        // The global inequalities use nonnegative multipliers.
        for(int j=B2;j<L;j++)F[j]*=F[j];
        value+=F[L-3]*5-2*F[L-2]+12*F[L-1]-F[HL]*base;
        g[HL]=-base;
        g[L-3]=5;g[L-2]=-2;g[L-1]=12;
        double bound=value;
        for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++){
            double coef[K],grad[K]={},val[grid*32];
            for(int l=0;l<K;l++){
                double s=0;for(int t=r[l];t<r[l+1];++t)s+=F[N*t+i]*F[N*t+j];coef[l]=s;
            }
            int q=0;
            for(auto &cell:regions[k]){
                double extra=cell.h*F[S+120+k]+(cell.w?F[pr[i][j]]+F[pr[j][i]]:0.);
                if(a[i]&(1<<j)){
                    if(cell.w)for(int u=a[i]&a[j];u;u&=u-1)extra+=F[link(__builtin_ctz(u),i,j)];
                    if(cell.h)extra+=F[sid(i,j,cell.h)]+F[sid(j,i,cell.h)];
                    double change=0.;
                    if(cell.w){
                        int e=eid(i,j);
                        double be=F[BET+2*e]+F[BET+2*e+1];
                        extra-=2.76*F[B2+e]+2.42*F[GAM+e]+1.38*be+.34*F[CUT+e];
                        extra+=F[B2+e]*(513./256)+F[OP+e]+2*F[GAM+e]+be*(19./512)+F[CUT+e]*(9./32);
                        change+=F[B2+e]+.5*(F[GAM+e]+4*be+F[CUT+e]*(15./32));
                        for(int r:this->extra[e])extra-=F[B1+r];
                    }else for(int r=0;r<cell.h;r++){
                        extra+=F[B1+cell.key[r]];
                        int e=cell.bn[r];extra+=.69*(F[B2+e]+F[GAM+e]+F[BET+2*e+cell.side[r]]);
                        change-=(F[B2+e]+F[GAM+e]+F[BET+2*e+cell.side[r]])*.5;
                    }
                    coef[0]+=change;
                    cell.apply(coef,extra,F[HL],val+q);q+=grid;
                    coef[0]-=change;
                }else {
                    double change=0.;
                    for(int r=0;r<cell.no;r++){
                        int e=cell.opp[r];extra-=F[OP+e]+.34*(F[GAM+e]-F[CUT+e]);
                        change+=(F[GAM+e]-F[CUT+e])*.5;
                    }
                    coef[0]+=change;
                    cell.apply(coef,extra,F[HL],val+q);q+=grid;
                    coef[0]-=change;
                }
            }
            value+=soft(q,val,mu,bound);q=0;
            for(auto &cell:regions[k]){
                double total=0;
                for(auto &node:cell.t){
                    double s=val[q++];if(s<=0)continue;total+=s;g[HL]+=s*cell.cols[K+1][&node-cell.t];
                    for(int l=0;l<K;l++)grad[l]+=s*node.x[l+1];
                    if(a[i]&(1<<j)){
                      if(cell.w){
                        int e=eid(i,j);
                        g[B2+e]+=s*((513./256)-2.76+node.x[1]);
                        g[OP+e]+=s;
                        g[GAM+e]+=s*(-.42+.5*node.x[1]);
                        g[BET+2*e]+=s*((19./512)-1.38+2*node.x[1]);
                        g[BET+2*e+1]+=s*((19./512)-1.38+2*node.x[1]);
                        g[CUT+e]+=s*((9./32)-.34+(15./64)*node.x[1]);
                      }else for(int r=0;r<cell.h;r++){
                        int e=cell.bn[r];
                        g[B2+e]-=s*(.5*node.x[1]-.69);
                        g[GAM+e]-=s*(.5*node.x[1]-.69);
                        g[BET+2*e+cell.side[r]]-=s*(.5*node.x[1]-.69);
                      }
                    }else for(int r=0;r<cell.no;r++){
                        int e=cell.opp[r];
                        g[OP+e]-=s;
                        g[GAM+e]+=s*(.5*node.x[1]-.34);
                        g[CUT+e]-=s*(.5*node.x[1]-.34);
                    }
                }
                if(cell.w){g[pr[i][j]]+=total;g[pr[j][i]]+=total;
                    for(int r:extra[eid(i,j)])g[B1+r]-=total;
                    for(int u=a[i]&a[j];u;u&=u-1)g[link(__builtin_ctz(u),i,j)]+=total;}
                if(cell.h&&(a[i]&(1<<j))){g[sid(i,j,cell.h)]+=total;g[sid(j,i,cell.h)]+=total;
                    for(int r=0;r<cell.h;r++)g[B1+cell.key[r]]+=total;}
                g[S+120+k]+=total*cell.h;
            }
            for(int l=0;l<K;l++)for(int t=r[l];t<r[l+1];t++){
                g[N*t+i]+=grad[l]*F[N*t+j];g[N*t+j]+=grad[l]*F[N*t+i];
            }
        }
        for(int i=0;i<N;i++){
            double val[4096];int q=0;
            for(auto &t:states[i]){
                double s=(F[L-2]-F[L-1])*t.r-F[L-3]*(t.d==4||t.d==7);
                for(auto j:t.subtract)s-=F[j];val[q++]=s;
            }
            value+=soft(q,val,mu,bound);q=0;
            for(auto &t:states[i]){
                double s=val[q++];if(s<=0)continue;
                g[L-3]-=s*(t.d==4||t.d==7);g[L-2]+=s*t.r;g[L-1]-=s*t.r;
                for(auto j:t.subtract)g[j]-=s;
            }
        }
        if(bound<record){record=bound;best=F;}
        for(int j=B2;j<L;j++)g[j]*=2*scale[j]*x[j];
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
   double rate=.01;
   arr g,u,y,w;
   double v=m.eval(x,g);
   int begin=0,end=0,n=1;
   for(int it=0;it<maxit;++it){
       if(m.record<stopping)break;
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
extern "C" double mix(const unsigned char *bits,double* out,int a,int b,int c,double p,int seed,const double *poly,double wt,double B){
    Model m;arr x{};m.init(bits,poly,wt);m.base=B;
    m.record=1e9;
    mt19937 rng(seed);normal_distribution<double> z;
    double avg[]={.57,.47,.365,.267,.160,.073,.028,.012,.008};
    double width[]={.062,.035,.038,.025,.009,.006,.003,.003,.003};
    for(int l=0;l<K;l++)for(int k=r[l];k<r[l+1];k++)for(int i=k*N;i<(k+1)*N;i++){
      double s=k==r[l]?min(.12/avg[l],2.):1.;
      m.scale[i]=s;
      x[i]=(k==r[l]?avg[l]:z(rng)*width[l])/s;
    }
    for(int k=S;k<L;k++)m.scale[k]=p;
    for(int k=L-3;k<L;k++){m.scale[k]=.8;x[k]=.012;}
    for(int k=B0;k<B0+360;k++)m.scale[k]=p*.6;
    for(int k=B1;k<B2;k++)m.scale[k]=p*.5;
    for(int k=B2;k<B2+60;k++){m.scale[k]=1.7;x[k]=.06;}
    for(int k=GAM;k<L-3;k++){m.scale[k]=1.;x[k]=.025;}
    m.scale[HL]=12.;x[HL]=sqrt(wt)/m.scale[HL];
    if(seed==0){
      for(int k=0;k<792;k++)x[k]=out[k]/m.scale[k];
      for(int k=0;k<351;k++)x[S+k]=out[792+k]/m.scale[S+k];
      for(int k=0;k<3;k++)x[L-3+k]=sqrt(out[792+351+k])/m.scale[L-3+k];
    }
    m.mu=seed?.0013:.0004;lbfgs(m,x,a);
    m.mu=.00020;lbfgs(m,x,b);
    m.mu=.000032;lbfgs(m,x,c);
    copy(m.best.begin(),m.best.end(),out);
    std::swap(out[HL],out[L-1]);std::swap(out[HL],out[L-2]);std::swap(out[HL],out[L-3]);
    for(int e=0;e<60;e++)out[OP+e]+=.34*(out[GAM+e]-out[CUT+e]);
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(m.a[i]&(1<<j)){
      for(const auto &cell:m.regions[m.edge[i][j]])if(cell.h==1){
        int e=cell.bn[0];out[B1+cell.key[0]]+=.69*(out[B2+e]+out[GAM+e]+out[BET+2*e+cell.side[0]]);
      }
    }
    return -m.record;
}
