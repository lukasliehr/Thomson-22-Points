// Verify a degree-seven labelled comparison for every admissible nonempty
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
    assert(rows==640 && types==49 && wt>=0 && wt<=32*(1<<16));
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
    constexpr int H=351,T=591,A=711,OP=951,M=1011,GAM=1071,BET=1131,CUT=1251,D=1311;
    auto pc=[](int a){return std::popcount(unsigned(a));};
    auto low=[](int a){assert(a>0);return std::countr_zero(unsigned(a));};
    for(int k=0;k<D+3;k++)assert(-16*U<=prices[k]&&prices[k]<=16*U);
    for(int k=M;k<D;k++)assert(prices[k]>=0 && prices[k]%512==0);
    I tV=prices[D],lo=prices[D+1],hi=prices[D+2];
    auto id=[&](int i,int j){assert(nb[i]&(1<<j));return dir[i][j]/2;};
    auto link=[&](int i,int j,int k){return T+2*id(j,k)+(low(nb[j]&nb[k])!=i);};
    auto sid=[&](int i,int j,int h){assert(1<=h&&h<=2);return H+(h-1)*120+dir[i][j];};
    I delconstant[60]{};
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(nb[i]&(1<<j)){
      int y=nb[i]&nb[j];assert(pc(y)==2);
      int e=id(i,j);
      delconstant[e]+=(prices[M+e]/256)*513+prices[OP+e]+2*prices[GAM+e]
         +(prices[BET+2*e]+prices[BET+2*e+1])/512*19+prices[CUT+e]/32*9;
      int k=0;
      for(int w=y;w;w&=w-1){
        int z=low(w);
        delconstant[e]+=prices[link(z,i,j)];
        for(int p:{i,j})delconstant[id(p,z)]-=prices[A+4*e+k++];
      }
    }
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
        assert(c<=4);
        int code=bits[k]*1000+100*c+10*std::min(d[i],d[j])+std::max(d[i],d[j]);
        I best=INT64_MAX;
        auto interval=[&](int domain,int weak,int gone,I correction,I tilt) {
            assert(domain>=0&&domain<types);
            const I *p=tab+I(domain)*rows*10;
            int offset=index[49*code+domain];assert(offset>0&&offset<num);
            const I *adj=delta+offset*rows;
            I orig=coef[0];
            coef[0]+=tilt;
            if(size+(coef[0]<0?-coef[0]:coef[0])>=(I(1)<<34)){best=INT64_MIN;coef[0]=orig;return;}
            I adjloss=loss+std::min(I(0),coef[0])-std::min(I(0),orig);
            W ans=W(1)<<88;
            for(int a=0;a<rows;a++){
                I y=U*(*p++);
                for(int l=0;l<7;l++)y+=coef[l]*(*p++);
                p+=2;ans=std::min(ans,W(y)+W(adj[a])*wt);
            }
            coef[0]=orig;
            correction+=prices[120+k]*gone;
            if(weak)correction+=prices[dir[i][j]]+prices[dir[j][i]];
            // Use 128 bits for the adjusted row. The raw integer minima
            // and the price contributions can have different signs.
            W amount=W(ans)+adjloss-W(correction)*(I(1)<<26);
            if(amount<INT64_MIN || amount>INT64_MAX){best=INT64_MIN;return;}
            best=std::min(best,I(amount));
        };
        if(bits[k]){
            assert(c==2);
            int e=id(i,j), y=nb[i]&nb[j];
            int corners[2]={low(y),low(y&(y-1))};
            if(d[i]>4&&d[j]>4)interval(3,1,0,delconstant[e],
               prices[M+e]+prices[GAM+e]/2+2*(prices[BET+2*e]+prices[BET+2*e+1])+prices[CUT+e]/64*15);
            for(int a=0;a<3;a++)for(int b=0;b<3;b++){
                int h=(a>0)+(b>0);
                I correction=h?prices[sid(i,j,h)]+prices[sid(j,i,h)]:0,tilt=0;
                for(int z=0;z<2;z++){
                    int m=z?b:a;
                    if(m){
                        int r=id(m==1?i:j,corners[z]);
                        correction+=prices[A+4*e+2*z+m-1];int endpoint=m==1?i:j,op=m==1?j:i;
                        int side=low(nb[endpoint]&nb[corners[z]])!=op;
                        tilt-=(prices[M+r]+prices[GAM+r]+prices[BET+2*r+side])/2;
                    }
                }
                interval(h,0,h,correction,tilt);
            }
        } else {
             int common=nb[i]&nb[j],n=0,x[6],y[6];
             for(int u=common;u;u&=u-1){
               int v=low(u);
               for(int t=nb[v]&(u&(u-1));t;t&=t-1){assert(n<6);x[n]=v;y[n++]=low(t);}
             }
             for(int h=0;h<=c;h++)for(int mask=0;mask<(1<<n);mask++){
               int q=pc(mask);if(2*q>c-h)continue;
               I price=0,tilt=0;int used=0;
               for(int u=mask;u;u&=u-1){
                 int t=low(u);used|=(1<<x[t])|(1<<y[t]);
                 int r=id(x[t],y[t]);
                 price-=prices[OP+r];tilt+=(prices[GAM+r]-prices[CUT+r])/2;
               }
               if(pc(used)==2*q)interval(4+c*(c+1)/2+h,0,h,price,tilt);
             }
        }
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
            if(ok){
                int x[10],y[10],n=0;
                for(int u=s;u;u&=u-1){
                    int j=low(u);if(d[j]==4)continue;
                    for(int t=nb[j]&(u&(u-1));t;t&=t-1){
                        int k=low(t);if(d[k]==4)continue;
                        assert(n<10);x[n]=j;y[n++]=k;
                    }
                }
                for(int z=0;z<(1<<n);z++){
                    int q=r+pc(z);
                    if(q>b || (b==7 && q>1) || (b==6 && q>3) || (b==5 && q>3))continue;
                    I u=v;
                    int count[N]={};
                    for(int t=z;t;t&=t-1){
                        int k=low(t);u+=prices[link(i,x[k],y[k])];
                        count[x[k]]++;count[y[k]]++;
                    }
                    for(int t=s;t;t&=t-1){
                        int j=low(t),h=count[j]+pc(w&nb[j]);
                        if(h)u+=prices[sid(i,j,h)];
                    }
                    best=std::min(best,u);
                }
            }
            if(!w)break;
        }
        if(best==INT64_MAX)return INT64_MIN;
        val+=W(best)*(I(1)<<26);
    }
    val+=W(delta[0])*wt;
    if(val<=0||val>=(W(1)<<76))return INT64_MIN;
    return I(val/(1<<14));
}
