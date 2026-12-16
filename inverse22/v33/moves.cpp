// Integer interval check of the force contribution from a moving point.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <string>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using Z=long long;
constexpr Z L=1LL<<23;
struct I {
    Z l,h;
    I(Z l,Z h):l(l),h(h){assert(l<=h && l>-(1LL<<34) && h<(1LL<<34));}
    I():I(0,0){}
    I(int v):I(v*L,v*L){}
    Z w()const{return h-l;}
    double mid()const{return (l+h)*.5/L;}
};
I operator-(I a){return {-a.h,-a.l};}
I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
I operator-(I a,I b){return {a.l-b.h,a.h-b.l};}
I operator*(I a,I b){
    assert(max(abs(a.l),abs(a.h))<1LL<<31&&max(abs(b.l),abs(b.h))<1LL<<31);
    Z A=a.l*b.l,B=a.l*b.h,C=a.h*b.l,D=a.h*b.h;
    return {min({A,B,C,D})>>23,(max({A,B,C,D})+L-1)>>23};
}
I sq(I a){I c=a*a;if(a.l<0&&a.h>0)c.l=0;return c;}
I rec(I a){assert(a.l>0);return {L*L/a.h,(L*L+a.l-1)/a.l};}
I half(I a){return {a.l>>1,(a.h+1)>>1};}
Z isq(Z x){Z r=sqrt((double)x);assert(r*r<=x&&(r+1)*(r+1)>x);return r;}
I chord(I t){return {max(L,isq(2*L*(L-t.h))),min(2*L,isq(2*L*(L-t.l))+1)};}
I unite(I a,I b){return {min(a.l,b.l),max(a.h,b.h)};}
I read(){Z a,b;cin>>a>>b;assert(cin);return {a,b};}
using Row=array<I,6>;
constexpr int N=16384;
Row T[15][N];
Row hull(Row a,Row b){for(int i=0;i<6;i++)a[i]=unite(a[i],b[i]);return a;}
Row poly(I r){
    int i=min(N-1,int((r.l-L)/(L/N)));
    int j=min(N-1,int((r.h-L)/(L/N)));
    int k=std::bit_width(unsigned(j-i+1))-1;
    return hull(T[k][i],T[k][j-(1<<k)+1]);
}
I C[4],cap;
I center;
array<int,5> weights;
long long calls;
using Box=array<I,5>;
bool discard(const Box &x){
    // e is the half-chord. Z0 is the variable Z of the proof.
    auto [M,D,e,Z0,V]=x;
    I Y=M+V;
    if(Y.l>L||Y.h<-L)return true;
    I q=sq(e),p=1-q;
    I g=e*D,t=M+g,s=M-g;
    if(t.l>cap.h||s.h<-L)return true;
    t.h=min(t.h,cap.h);s.l=max(-L,s.l);s.h=min(s.h,cap.h);
    if(s.l>s.h)return true;
    // Cauchy applied to the two sums and differences of moving labels.
    I B=1-sq(M),z2=sq(Z0);
    if(M.l>-4*L/5 && (z2.l>(p*(B-(M+1)*V)).h || z2.l>(p*(B-(M-1)*V)).h))return true;
    I X=half(D)+Z0,H=Z0+(half(1)-q)*D;
    // Subtract the projections of n and eta on the span of m and xi.
    // The projected squared length of eta also bounds gamma below.
    I N0=M-q*Y,A0=half(D)-Z0,E0=sq(A0)+p*sq(Y);
    I nr=p-(sq(X)*p+sq(N0))-q*E0, er=p-E0;
    if(nr.h<0 || er.h<0 || sq(p*X*Y+N0*A0).l>(nr*er).h)return true;
    I u=-e*V-H,v=-e*V+H;
    if(sq(u).l>(p*(1-sq(t))).h||sq(v).l>(p*(1-sq(s))).h)return true;
    I r=chord(t),j=chord(s);
    // Both radial coefficients decrease with either chord. Evaluate the
    // divided difference at the two ordered corners to avoid dependency.
    I k=half(rec(r*sq(r))+rec(j*sq(j)));
    auto chord_slope=[](I a,I b){I h=a*b;return 2*(sq(a)+h+sq(b))*rec((a+b)*(h*sq(h)));};
    I slope(chord_slope(I(r.h,r.h),I(j.h,j.h)).l,chord_slope(I(r.l,r.l),I(j.l,j.l)).h);
    Row P=poly(r),R=poly(j);
    I t1=P[1]+(q-center)*P[4],t2=P[2]+(q-center)*P[5];
    I s1=R[1]+(q-center)*R[4],s2=R[2]+(q-center)*R[5];
    I g0=half(P[0]*rec(r)+R[0]*rec(j));
    I g1=half(P[3]*rec(r)+R[3]*rec(j));
    I g2=-C[0];
    if(cap.h>L/4){
        g0=g0+C[1]+center*C[2];g1=g1+C[2];g2=g2+C[3];
    }
    // Recenter only the quadratic in q. Keep the two moving directions
    // combined before interval evaluation, with H denoting J of the proof.
    I Q=half(I(q.l+q.h,q.l+q.h));
    I out=g0+(Q-center)*g1+g2*sq(Q)+(q-Q)*(g1+2*Q*g2)+g2*sq(q-Q);
    I A=t2+s2;
    out=out+(k-q*(t1+s1))*V + (slope*D+e*(s1-t1))*H + rec(p)*(A*(sq(H)+q*sq(V))+2*e*(t2-s2)*H*V);
    if(out.h<0){for(auto a:x)cerr<<a.mid()<<" ";cerr<<" out "<<out.mid()<<"\n";exit(2);}
    return out.l>=0;
}
void verify(Box x,int depth){
    ++calls;
    if(discard(x))return;
    if(depth>100){for(auto a:x)cerr<<a.mid()<<" ";cerr<<" failed\n";exit(3);}
    int j=-1; Z best=0;
    for(int i=0;i<5;i++)if(x[i].w()>1 && x[i].w()*weights[i]>best)j=i,best=x[i].w()*weights[i];
    assert(j>=0);
    Box y=x;
    y[j].l=x[j].h=(x[j].l+x[j].h)>>1;
    verify(y,depth+1);
    verify(x,depth+1);
}
int main(int argc,char** argv){
    assert(argc==3);
    assert(string(argv[1])=="low"||string(argv[1])=="high");
    assert(string(argv[2])=="0"||string(argv[2])=="1");
    for(auto &c:C)c=read();
    for(auto &r:T[0])for(auto &v:r)v=read();
    for(int k=1;k<=14;k++)for(int j=0;j+(1<<k)<=N;j++)T[k][j]=hull(T[k-1][j],T[k-1][j+(1<<(k-1))]);
    bool high=string(argv[1])=="high";
    bool close=string(argv[2])=="1";
    if(high)weights=close?array{20,6,20,4,1}:array{20,5,30,2,1};
    else weights=close?array{20,3,5,4,1}:array{20,6,20,4,3};
    auto rational=[](Z x,Z y){return I(x*L/y,(x*L+y-1)/y);};
    center=rational(high?65:20,1000);
    cap=rational(close?475:115,1000);
    I e=high?I(L/5,rational(303,1000).h):I(0,rational(1,5).h);
    verify({I(-L,cap.h),I(0,2*L),e,I(-L,L),I(-2*L,2*L)},0);
    cout<<"PASS moving labels "<<argv[1]<<" cap "<<(close?".475":".115")<<" boxes "<<calls<<"\n";
}
