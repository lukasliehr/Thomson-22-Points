// Degree-seven Legendre factors plus calibrated pair polynomials for every admissible nonempty
// set of weak diagonals of a triangulation. No floating point operations.
#include <cstdint>
#include <cassert>
#include <algorithm>
#include <limits>
#include <bit>
#ifdef NDEBUG
#error Assertions required
#endif
namespace {
using I=int64_t;using W=__int128;
constexpr int N=22,P=231,S=36*N;
constexpr I U=I(1)<<30;
constexpr int ranks[]={12,5,5,3,3,4,4};
}
extern "C" int64_t verify(const unsigned char*bits,const int64_t*tab,int rows,int types,
                         const int16_t*F,const int64_t*prices,const int32_t*index,const int64_t*delta,int num,int wt) {
    // All t-domain labels are constructed in Python. Types 0..3 are
    // strong with 2,1,0 common contacts, and weak. Type 4+c(c+1)/2+h
    // is a nonedge with c common mesh neighbors, h of which are lost.
    assert(rows==640 && types==49 && wt>=0 && wt<=32);
    int nb[N]={},dir[N][N]{},pair[N][N]{},d[N]{},edges=0;
    for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++){
        pair[i][j]=pair[j][i]=k;
        if(!bits[k])continue;
        assert(bits[k]==1&&edges<60);
        nb[i]|=1<<j;nb[j]|=1<<i;d[i]++;d[j]++;
        dir[i][j]=2*edges;dir[j][i]=2*edges+1;edges++;
    }
    assert(edges==60);
    for(int a:d)assert(a>=4&&a<=8);
    for(int k=0;k<354;k++)assert(-16*U<=prices[k]&&prices[k]<=16*U);
    I tV=prices[351],lo=prices[352],hi=prices[353];
    assert(tV>=0&&lo>=0&&hi>=0);
    // Negative of the three global slack terms.
    W val=W(-5*tV+2*lo-12*hi)*(I(1)<<26);
    for(int k=0;k<S;k++)val-=W(F[k])*F[k]*(I(1)<<26);
    for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++){
        I coef[7]={},loss=0,size=U;
        for(int l=0,m=0;l<7;l++){
            I z=0;
            for(int t=0;t<ranks[l];t++,m++)z+=I(F[m*N+i])*F[m*N+j];
            coef[l]=z;loss+=std::min(I(0),z);
            size+=z<0?-z:z;
        }
        if(size>=(I(1)<<34))return INT64_MIN;
        int c=std::popcount(unsigned(nb[i]&nb[j]));
        assert(c<=8&&(!bits[k]||c==2));
        int code=bits[k]*1000+100*c+10*std::min(d[i],d[j])+std::max(d[i],d[j]);
        assert(c<=8);
        W best=W(1)<<88;
        auto interval=[&](int domain,int weak,int gone) {
            assert(domain>=0&&domain<types);
            const I *p=tab+I(domain)*rows*10;
            int offset=index[49*code+domain];assert(offset>0&&offset<num);
            const I *adj=delta+offset*rows;
            W ans=W(1)<<88;
            for(int a=0;a<rows;a++){
                I y=U*(*p++);
                for(int l=0;l<7;l++)y+=coef[l]*(*p++);
                p+=2;
                ans=std::min(ans,W(y)+W(adj[a])*wt*(1<<16));
            }
            I correction=prices[120+k]*gone;
            if(weak)correction+=prices[dir[i][j]]+prices[dir[j][i]];
            // Use 128 bits for the adjusted row. The raw integer minima
            // and the price contributions can have different signs.
            W amount=W(ans)+loss-W(correction)*(I(1)<<26);
            best=std::min(best,amount);
        };
        if(bits[k]){
            assert(c==2);
            for(int h=0;h<=2;h++)interval(h,0,h);
            if(d[i]>4&&d[j]>4)interval(3,1,0);
        } else for(int h=0;h<=c;h++)interval(4+c*(c+1)/2+h,0,h);
        if(best==INT64_MIN)return INT64_MIN;
        val+=best;
    }
    for(int i=0;i<N;i++){
        I best=INT64_MAX;
        for(int w=nb[i];;w=(w-1)&nb[i]){
            int s=nb[i]^w,r=std::popcount(unsigned(w)),b=d[i]-r;
            bool ok=b>=4&&b<=7&&r<=b&&(b!=7||r<=1)&&(b!=6||r<=3);
            // Sums for the two sets of consistency prices. Count each
            // unordered pair of neighbors touching a weak edge once.
            I v=tV*(b==4||b==7)+(hi-lo)*r;
            for(int u=w;ok&&u;u&=u-1){
                int j=__builtin_ctz(u);
                if((nb[j]&w)||d[j]==4){ok=false;break;}
                v+=prices[dir[i][j]];
                for(int l=s|(u&(u-1));l;l&=l-1)v+=prices[120+pair[j][__builtin_ctz(l)]];
            }
            if(ok)best=std::min(best,v);
            if(!w)break;
        }
        if(best==INT64_MAX)return INT64_MIN;
        val+=W(best)*(I(1)<<26);
    }
    val+=W(delta[0])*wt*(1<<16);
    if(val<=0||val>=(W(1)<<76))return INT64_MIN;
    return I(val/(1<<14));
}
