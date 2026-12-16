// Rank-three screen. Floating LAPACK and the proximal iteration only propose
// matrices. accept() uses the exact support lines and integer congruences.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <vector>
#include <limits>
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif

extern "C" void dsyev_(const char *,const char *,const int *,double *,const int *,
                       double *,double *,const int *,int *,size_t,size_t);
namespace {
using I = int64_t;
using Wide = __int128;
using std::array;
using std::vector;
constexpr int N=22, P=231;
constexpr I GRID=1<<10, QUNIT=I(1)<<38, UNIT=I(1)<<24;
constexpr double step=0.47;
using Mat = array<array<double,N>,N>;
static_assert(sizeof(Mat)==sizeof(double)*N*N);
struct Point { I t,q; };
struct Curve {
    vector<Point> nodes;
    vector<double> xbreak, shifted;
    double initial;
    I minimum(I x) const {
        // Nodes are in order of decreasing product, with increasing
        // abscissae where the minimizing affine function changes.
        auto value=[&](size_t k) {return nodes[k].q + 32*x*nodes[k].t;};
        size_t a=0, b=nodes.size()-1;
        while(a<b) {
            size_t k=(a+b)/2;
            if(value(k+1)<value(k)) a=k+1;
            else b=k;
        }
        return value(a);
    }
    void prepare(int v,bool first) {
        (void)first;
        int e=v/1024, d=8+(v%1024)/128+(v/16)%8, c=v%16;
        if(e)initial=std::clamp(.677-.048*(d-11)+.017*(2-c),.50,.74);
        else if(c==0)initial=-.67-.026*(d-11);
        else if(c==1)initial=-.13-.11*(d-11);
        else initial=std::clamp(.124-.102*(d-11)+.10*(c-2),-.24,.34);
        std::reverse(nodes.begin(),nodes.end());
        for(size_t k=1;k<nodes.size();++k) {
            auto a=nodes[k-1], b=nodes[k];
            assert(a.t>b.t);
            double x=double(b.q-a.q)*GRID/(2.*QUNIT*(a.t-b.t));
            xbreak.push_back(x);
            shifted.push_back(x-step*a.t/GRID);
            shifted.push_back(x-step*b.t/GRID);
        }
        assert(std::is_sorted(xbreak.begin(),xbreak.end()));
        assert(std::is_sorted(shifted.begin(),shifted.end()));
    }
    double prox(double x) const {
        auto k=std::upper_bound(shifted.begin(),shifted.end(),x)-shifted.begin();
        return (k&1)?xbreak[k/2]:x+double(nodes[k/2].t)*step/GRID;
    }
    double estimate(double x) const {
        auto k=std::upper_bound(xbreak.begin(),xbreak.end(),x)-xbreak.begin();
        return double(nodes[k].q)/QUNIT+2*x*nodes[k].t/GRID;
    }
};
struct Table {
    I base;
    int inv_eta;
    array<Curve,2048> curves;
    void read(const char *file) {
        std::ifstream in(file);
        assert(in>>inv_eta>>base);
        assert((inv_eta>=10 && inv_eta<=1000) && base>=-(I(1)<<55) && base<=(I(1)<<55));
        for(int v=0;v<2048;++v){
            int id,len;
            assert(in>>id>>len); assert(id==v && len>=0 && len<=2049);
            auto &a=curves[id];
            a.nodes.resize(len);
            if(!len)continue;
            assert(len>=2);
            for(auto &p:a.nodes) {
                assert(in>>p.t>>p.q);
                assert(-GRID<=p.t && p.t<=GRID && -(I(1)<<52)<=p.q && p.q<=(I(1)<<52));
            }
            // The generating script proves the lower envelope. Check convexity
            // exactly here as the binary search for its minimum needs this.
            for(int j=2;j<len;++j) {
                auto p=a.nodes[j-2],q=a.nodes[j-1],r=a.nodes[j];
                assert(Wide(q.q-p.q)*(r.t-q.t)<Wide(r.q-q.q)*(q.t-p.t));
            }
            a.prepare(id,inv_eta==100);
        }
        in>>std::ws;assert(in.eof());
    }
};
Table table;
using Graph=array<const Curve*,P>;
Graph decode(const unsigned char *key) {
    // Decode graph6, with the terminating newline included.
    assert(key[0]==85 && key[40]==10 && ((key[39]-63)&7)==0);
    uint32_t nb[N]={};
    for(int j=0,k=0;j<N;++j)for(int i=0;i<j;++i,++k){
        int w=key[1+k/6]-63;assert(0<=w && w<64);
        if((w>>(5-k%6))&1) {nb[i]|=1u<<j;nb[j]|=1u<<i;}
    }
    Graph graph{};
    for(int i=0,k=0;i<N;++i)for(int j=i+1;j<N;++j,++k) {
        int e=(nb[i]>>j)&1;
        int c=__builtin_popcount(nb[i]&nb[j]);
        int d1=__builtin_popcount(nb[i]),d2=__builtin_popcount(nb[j]);
        if(d1>d2)std::swap(d1,d2);
        assert(d1>=4 && d2<=10 && (!e || c==2));
        graph[k]=&table.curves[1024*e+16*(8*(d1-4)+(d2-4))+c];
        assert(!graph[k]->nodes.empty());
    }
    return graph;
}

// Exact verification. x is symmetric and u has approximate eigenvectors
// as its rows. All entries, including shift, use units 2^-24.
using IntMat=array<array<I,N>,N>;
bool accept(const Graph &graph,const IntMat &x,const IntMat &u,I shift,I margin) {
    constexpr I cap=64*UNIT;
    if(shift< -cap || shift>cap || margin<0 || margin>QUNIT)return false;
    Wide total=table.base;
    for(int i=0,k=0;i<N;++i) {
        for(int j=0;j<N;++j) {
            if(x[i][j]!=x[j][i] || x[i][j]< -cap || x[i][j]>cap ||
               u[i][j]< -2*UNIT || u[i][j]>2*UNIT)return false;
            if(i<j)total+=graph[k++]->minimum(x[i][j]);
        }
        total+=x[i][i]*(QUNIT/UNIT);
    }
    total+=22*shift*(QUNIT/UNIT)-11*QUNIT;
    total=(total-margin)*2048; // units 2^-49
    if(total<=0)return false;

    // M = U U^T, D = U (X+shift I) U^T.
    // Products in M and U (X+shift I) are safely in int64_t.
    IntMat y{};
    for(int i=0;i<N;++i) {
        for(int k=0;k<N;++k)for(int j=0;j<N;++j)y[i][j]+=u[i][k]*x[k][j];
        for(int j=0;j<N;++j)y[i][j]+=u[i][j]*shift;
    }
    I lower[N]={};
    Wide upper[N]={};
    for(int i=0;i<N;++i)for(int j=0;j<=i;++j) {
        I m=0; Wide d=0;
        for(int k=0;k<N;++k){
            m+=u[i][k]*u[j][k];
            d+=Wide(y[i][k])*u[j][k];
        }
        if(i==j) {lower[i]+=m;upper[i]+=d;}
        else {
            if(m<0)m=-m;
            if(d<0)d=-d;
            lower[i]-=m;lower[j]-=m;
            upper[i]+=d;upper[j]+=d;
        }
    }
    I h=*std::min_element(lower,lower+N);
    if(h<UNIT*UNIT/2)return false;
    // h I <= M, D <= diag(upper), so these three ratios dominate the
    // three largest positive eigenvalues, allowing zeros as padding.
    std::partial_sort(upper,upper+3,upper+N,std::greater<Wide>());
    for(int i=0;i<3 && upper[i]>0;++i) {
        Wide z=(upper[i]+h-1)/h;
        if(z>(Wide(1)<<50))return false;
        total-=z*z;
    }
    return total>0;
}

// The remainder is numerical proposal code. Each successful graph exits
// exclusively through the exact accept() test above.
bool candidate(const Graph &graph,const Mat &x,const Mat &u,double shift,I margin) {
    if(!(std::abs(shift)<=64))return false;
    IntMat a,v;
    for(int i=0;i<N;++i)for(int j=0;j<N;++j) {
        if(!(std::abs(x[i][j])<=64 && std::abs(u[i][j])<=2))return false;
        a[i][j]=std::llround(x[i][j]*UNIT);
        v[i][j]=std::llround(u[i][j]*UNIT);
    }
    return accept(graph,a,v,std::llround(shift*UNIT),margin);
}
int test(const Graph &graph,int iters,I margin,double momentum) {
    Mat x{},prev{};
    for(int i=0,k=0;i<N;++i) {
        x[i][i]=1;
        for(int j=i+1;j<N;++j)x[i][j]=x[j][i]=graph[k++]->initial;
    }
    prev=x;
    constexpr int LWORK=1280;
    double work[LWORK],ev[N];
    for(int it=0;it<iters;++it) {
        Mat u=x;
        int info;
        dsyev_("V","U",&N,u[0].data(),&N,ev,work,&LWORK,&info,1,1);
        if(info!=0)return 0;
        double shift=(22-ev[N-1]-ev[N-2]-ev[N-3])/3;
        double score=double(table.base)/QUNIT-11+22*shift;
        for(int k=N-3;k<N;++k) score-=.5*std::pow(std::max(ev[k]+shift,0.),2);
        for(int i=0,k=0;i<N;++i) {
            score+=x[i][i];
            for(int j=i+1;j<N;++j)score+=graph[k++]->estimate(x[i][j]);
        }
        if(score>double(margin)/QUNIT && candidate(graph,x,u,shift,margin))return it+1;
        for(int i=0,k=0;i<N;++i)for(int j=i;j<N;++j) {
            double q=0;
            for(int p=N-3;p<N;++p)q+=(ev[p]+shift)*u[p][i]*u[p][j];
            double t=x[i][j]-step*q;
            double v=(i==j?t+step:graph[k++]->prox(t));
            x[i][j]=x[j][i]=v+momentum*(v-prev[i][j]);
            prev[i][j]=v;
        }
    }
    return 0;
}
}
extern "C" void supports(const char *file) { table.read(file); }
extern "C" void screen(int count,const unsigned char *raw,int iters,I margin,
                       double momentum,unsigned char *out) {
    assert(count>=0 && count<=65536 && iters>0 && iters<256);
    for(int i=0;i<count;++i)out[i]=test(decode(raw+i*41),iters,margin,momentum);
}
#ifndef SHARED
#include <iostream>
int main(int argc,char **argv){
    assert(argc>=4 && argc<=6);
    supports(argv[1]);
    std::ifstream in(argv[2],std::ios::binary);
    std::ofstream out(argv[3],std::ios::binary);
    assert(in && out);
    int iters=argc>4?std::stoi(argv[4]):32;
    assert(iters>=1 && iters<256);
    double momentum=argc>5?std::stod(argv[5]):.60;
    std::array<unsigned char,41> buf{};
    unsigned long long histogram[256]={},count=0;
    while(in.read(reinterpret_cast<char*>(buf.data()),41)){
        int k=test(decode(buf.data()),iters,0,momentum);
        if(k==0)out.write(reinterpret_cast<char*>(buf.data()),41);
        histogram[k]++;count++;
    }
    assert(in.eof()&&in.gcount()==0);
    out.flush();assert(out.good());
    for(int k=1;k<=iters;k++)if(histogram[k])std::cout<<"round "<<k<<" removed "<<histogram[k]<<"\n";
    std::cout<<"records "<<count<<" removed "<<count-histogram[0]<<" remain "<<histogram[0]<<"\n";
}
#endif
