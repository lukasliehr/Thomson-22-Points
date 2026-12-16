#include <assert.h>
#define FILTER cap_filter
static int counts7[MAXN+1][MAXN+1];
static int cap_filter(int nbtot,int nbop,int doflip) {
    int a=0, b=0;
    for(int i=0;i<nv;++i) {
        if (degree[i]>7) return 0;
        a+=(degree[i]==4);
        b+=degree[i]>6?degree[i]-6:0;
    }
    return b>=1 && a+b<=9 && counts7[a][b]++<1000;
}
