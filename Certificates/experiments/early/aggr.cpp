#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
#include <array>
#include <bit>
using namespace std;
using I=int64_t;
struct Table {
    I score[2048], base;
    void read(const char*file) {
        ifstream f(file); int eta;
        assert(f>>eta>>base);
        for (int i=0;i<2048;i++) {
            int id,len;
            assert(f>>id>>len);assert(id==i && len>=0 && len<=2049);
            I q=INT64_MAX;
            // Min of lower linear chord + t^2 over a segment. Bound by min(endpoint ordinates)+min(t^2).
            int last=0;I z=0;
            for(int j=0;j<len;++j) {
                int t;I p;assert(f>>t>>p);
                assert(abs(t)<=1024 && abs(p)<(1LL<<52));
                if(j) {
                    assert(last<t);
                    // Exact convex quadratic, in units of 2^-38.
                    constexpr I W=1LL<<18;
                    I diff=p-z, L=t-last, a=-2*W*L*last, b=-2*W*L*t;
                    I v;
                    if(diff>=a)v=z+W*last*last;
                    else if(diff<=b)v=p+W*t*t;
                    else {
                        I den=4*W*L*L;
                        __int128 h=diff-a;
                        v=z+W*last*last-I((h*h+den-1)/den);
                    }
                    q=min(q,v);
                }
                z=p;last=t;
            }
            score[i]=q;
        }
    }
};
int main(int argc,char**argv){
    assert(argc>=4);vector<Table> tab(argc-3);for(int i=3;i<argc;i++)tab[i-3].read(argv[i]);
    ifstream in(argv[1]);ofstream out(argv[2]);assert(in && out);
    unsigned char buf[41];long num=0,passed=0;
    long long sums[11]={},left[11]={};
    while(in.read((char*)buf,41)){
        unsigned nb[22]={},d[22];assert(buf[0]==85&&buf[40]==10);
        for(int j=0,k=0;j<22;j++)for(int i=0;i<j;++i,++k){
            if(((buf[1+k/6]-63)>>(5-k%6))&1) {nb[i]|=1u<<j;nb[j]|=1u<<i;}
        }
        int md=0;for(int i=0;i<22;i++){d[i]=popcount(nb[i]);assert(d[i]>=4&&d[i]<=10);md=max(md,int(d[i]));d[i]-=4;}
        int ids[231];
        for(int j=0,k=0;j<22;j++)for(int i=0;i<j;i++)
            ids[k++]=1024*((nb[i]>>j)&1)+16*(8*min(d[i],d[j])+max(d[i],d[j]))+popcount(nb[i]&nb[j]);
        ++num;++sums[md];bool cut=false;
        for(auto &t:tab){
            I v=t.base;
            for(auto x:ids){assert(t.score[x]!=INT64_MAX);v+=t.score[x];}
            if(v>0){cut=true;break;}
        }
        if(!cut){out.write((char*)buf,41);++left[md];++passed;}
    }
    assert(in.eof()&&in.gcount()==0);out.flush();assert(out.good());
    for(int k=6;k<=10;k++)cout<<k<<" raw "<<sums[k]<<" left "<<left[k]<<"\n";
    cout<<"all "<<num<<" left "<<passed<<endl;
}
