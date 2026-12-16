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
constexpr int K=7,N=22,P=231,R=36,S=R*N,grid=32,history=13;
constexpr int L=S+120+P+3;
constexpr int r[]={0,12,17,22,25,28,32,36};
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
    void make(double a,double b){
        for(int p=0;p<grid;p++){
            double s=a+(b-a)*p/(grid-1);auto &x=t[p].x;
            x[0]=-1/sqrt(2-2*s);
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
struct Star {int d,r;vector<int> subtract;};
struct Model{
    vector<Pair> regions[P];vector<Star> states[N];
    int pr[N][N]{},edge[N][N]{};
    double scale[L],mu;
    arr best;
    double record=0;
    int a[N]{};
    void init(const unsigned char*bits){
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
                Pair t;t.w=w;t.h=h;t.make(lo,hi);regions[k].push_back(t);
            };
            constexpr double t=.475,b=.795,l=.334978;
            if(bits[k]){
                assert(c==2);add(0,0,t,b);add(0,1,.515,b);add(0,2,.626,b);if(can)add(1,0,l,t);
            }else for(int h=0;h<=c;h++){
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
                if(ok){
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
        double value=185.28753615;
        for(int k=0;k<L;k++)F[k]=scale[k]*x[k];
        for(int k=0;k<S;k++){g[k]=2*F[k];value+=F[k]*F[k];}
        for(int k=S;k<L;k++)g[k]=0.;
        // The global inequalities use nonnegative multipliers.
        for(int j=L-3;j<L;j++)F[j]*=F[j];
        value+=F[L-3]*5-2*F[L-2]+12*F[L-1];
        g[L-3]=5;g[L-2]=-2;g[L-1]=12;
        double bound=value;
        for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++){
            double coef[K],grad[K]={},val[grid*12];
            for(int l=0;l<K;l++){
                double s=0;for(int t=r[l];t<r[l+1];++t)s+=F[N*t+i]*F[N*t+j];coef[l]=s;
            }
            int q=0;
            for(auto &cell:regions[k]){
                double extra=cell.h*F[S+120+k]+(cell.w?F[pr[i][j]]+F[pr[j][i]]:0.);
                for(auto &node:cell.t)val[q++]=extra+node.eval(coef);
            }
            value+=soft(q,val,mu,bound);q=0;
            for(auto &cell:regions[k]){
                double total=0;
                for(auto &node:cell.t){
                    double s=val[q++];if(s<=0)continue;total+=s;
                    for(int l=0;l<K;l++)grad[l]+=s*node.x[l+1];
                }
                if(cell.w){g[pr[i][j]]+=total;g[pr[j][i]]+=total;}
                g[S+120+k]+=total*cell.h;
            }
            for(int l=0;l<K;l++)for(int t=r[l];t<r[l+1];t++){
                g[N*t+i]+=grad[l]*F[N*t+j];g[N*t+j]+=grad[l]*F[N*t+i];
            }
        }
        for(int i=0;i<N;i++){
            double val[200];int q=0;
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
        for(int j=L-3;j<L;j++)g[j]*=2*scale[j]*x[j];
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
extern "C" double mix(const unsigned char *bits,double* out,int a,int b,int c,double p,int seed){
    Model m;arr x{};m.init(bits);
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
    for(int k=L-3;k<L;k++){m.scale[k]=.8;x[k]=.012;}
    m.mu=.0013;lbfgs(m,x,a);
    m.mu=.00020;lbfgs(m,x,b);
    m.mu=.000032;lbfgs(m,x,c);
    copy(m.best.begin(),m.best.end(),out);
    return -m.record;
}
