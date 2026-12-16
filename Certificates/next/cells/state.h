#pragma once
#include <cstdint>
#include <bit>
#include <cassert>
using Mask=uint64_t;
struct Constraints {
    int a[22]{},must[22]{},can[22]{},no[22]{},opp[22]{},deg[22]{},pair[22][22]{},e[22][22]{},low[231]{},high[231]{};
    int u[60],v[60],np[60],id[231]{};
    Mask used=0,free=0;
    bool possible=true;
    Constraints(const unsigned char*bits,Mask W,Mask off){
        assert(!((W|off)>>60)&&!(W&off));
        int ne=0;
        for(int i=0,k=0;i<22;i++)for(int j=i+1;j<22;j++,k++){
            pair[i][j]=pair[j][i]=k;
            assert(bits[k]<=1);
            if(!bits[k])continue;
            assert(ne<60);
            u[ne]=i;v[ne]=j;np[ne]=k;id[k]=ne;e[i][j]=e[j][i]=ne++;
            deg[i]++;deg[j]++;a[i]|=1<<j;a[j]|=1<<i;
        }
        assert(ne==60);
        for(int i=0;i<22;i++)assert(deg[i]>=4&&deg[i]<=8);
        for(int l=0;l<60;l++){
            int i=u[l],j=v[l];
            assert(std::popcount(unsigned(a[i]&a[j]))==2);
            if((W>>l)&1){
                must[i]|=1<<j;must[j]|=1<<i;
                for(int s=a[i]&a[j];s;s&=s-1)opp[__builtin_ctz(s)]++;
            }
            if(deg[i]==4||deg[j]==4||((off>>l)&1)) {no[i]|=1<<j;no[j]|=1<<i;}
        }
        if(std::popcount(W)>6){possible=false;return;}
        for(int i=0;i<22;i++)for(int s=must[i];s;s&=s-1){
            int j=__builtin_ctz(s);
            for(int t=a[i]&a[j];t;t&=t-1){int h=__builtin_ctz(t);no[i]|=1<<h;no[h]|=1<<i;}
        }
        for(int i=0;i<22;i++){
            if(no[i]&must[i]){possible=false;return;}
            can[i]=a[i]&~no[i];
            if(std::popcount(W)==6)can[i]=must[i];
        }
        // Every admissible extension has a state at each vertex.
        bool changed;
        do {
            changed=false;
            int lo=0,hi=0,V=0;
            for(int i=0;i<22;i++){
                int required=can[i],allowed=0,rlo=10,rhi=-1,vlo=1;
                for(int s=can[i];;s=(s-1)&can[i]){
                    if(ok(i,s)){
                        required&=s;allowed|=s;
                        int r=__builtin_popcount(s),d=deg[i]-r;
                        if(r<rlo)rlo=r;if(r>rhi)rhi=r;if(d==5||d==6)vlo=0;
                    }
                    if(!s)break;
                }
                if(rhi<0){possible=false;return;}
                lo+=rlo;hi+=rhi;V+=vlo;
                int newMust=required&~must[i],newOff=can[i]&~allowed;
                if(newMust||newOff){
                    changed=true;
                    must[i]=required;can[i]=allowed;
                    for(int t=newMust;t;t&=t-1)must[__builtin_ctz(t)]|=1<<i;
                    for(int t=newOff;t;t&=t-1)can[__builtin_ctz(t)]&=~(1<<i);
                }
            }
            if(lo>12||hi<2||V>5||(hi<=3&&V>4)){possible=false;return;}
        }while(changed);
        for(int i=0,k=0;i<22;i++)for(int j=i+1;j<22;j++,k++){
            int c=a[i]&a[j];
            low[k]=__builtin_popcount(c&(must[i]|must[j]));
            high[k]=__builtin_popcount(c&(can[i]|can[j]));
            if(bits[k]){
                int l=id[k];
                if(must[i]>>j&1)used|=Mask(1)<<l;
                else if(can[i]>>j&1)free|=Mask(1)<<l;
            }
        }
        if(std::popcount(used)>6||!(used|free))possible=false;
    }
    bool ok(int i,int w)const{
        if((w&must[i])!=must[i]||(w&~can[i]))return false;
        int r=__builtin_popcount(w),d=deg[i]-r,q=r+opp[i];
        if(d<4||d>7||q>d||(d==7&&q>1)||(d==6&&q>3))return false;
        for(int s=w;s;s&=s-1)if(a[__builtin_ctz(s)]&w)return false;
        return true;
    }
    bool allow(int k,int w,int h)const{
        if(w)return can[u[id[k]]]>>v[id[k]]&1;
        if(low[k]>h||high[k]<h)return false;
        if(k==np[id[k]]&&((must[u[id[k]]]>>v[id[k]])&1))return false;
        return true;
    }
};
