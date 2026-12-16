// Fast numerical oracle, output always independently verified.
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
#ifndef DIM
#define DIM 9
#endif
#ifndef GRID
#define GRID 40
#endif
constexpr int K=DIM,N=22,P=231,grid=GRID,history=14;
constexpr int r[]={0,12,17,22,25,28,32,36,39,42,45,48,51,54,57};
constexpr int R=r[K],S=R*N,L=S+120+P+3;
using arr=array<double,L>;
struct Pair {
    alignas(64) double t[K+1][grid];
    int w,h;
    void make(double a,double b,const double* poly,double wt){
        for(int p=0;p<grid;p++){
            double s=a+(b-a)*p/(grid-1);double y=0;
            for(int j=9;j>=0;j--)y=y*s+poly[j];
            t[0][p]=-1/sqrt(2-2*s)-wt*y;
            t[1][p]=2*s;t[2][p]=3*s*s-1;
            for(int j=2;j<K;++j) t[j+1][p]=((2*j+1)*s*t[j][p]-j*t[j-1][p])/(j+1);
        }
    }
    void apply(const double*coef,double c,double *val)const{
        for(int i=0;i<grid;i++){
            double s=t[0][i]+c;
            for(int j=0;j<K;j++)s+=t[j+1][i]*coef[j];
            val[i]=s;
        }
    }
};
static double soft(int n,double *y,double mu,double &bound){
    double m=-1e30;
    for(int i=0;i<n;++i)m=max(m,y[i]);
    bound+=m;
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
#include "grid.inc"
