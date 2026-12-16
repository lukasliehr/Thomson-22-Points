#include <assert.h>
#define FILTER cap_filter
#define SUMMARY cap_summary
typedef unsigned long long ull_count;
static ull_count counts[MAXN+1][3*MAXN+1][MAXN+1];
static int cap_filter(int nbtot,int nbop,int doflip) {
    int a=0, b=0, c=0;
    for(int i=0;i<nv;++i) {
        a+=(degree[i]==4);
        b+=degree[i]>6?degree[i]-6:0;
        if(c<degree[i])c=degree[i];
    }
    ++counts[a][b][c];
    return b<=0;
}
static void cap_summary(void) {
    for(int a=0;a<=nv;++a)for(int b=0;b<=3*nv;++b)
      for(int c=0;c<=nv;++c)if(counts[a][b][c])fprintf(stderr,"%d %d %d %llu\n",a,b,c,counts[a][b][c]);
}
