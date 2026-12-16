/* First filter. In the 4-connected triangulation the completed degree D=d+w
   is at most 2d <= 10 if d<=5, <=9 if d=6, and <=8 if d=7. */
#include <assert.h>
#define FILTER select_completed
static int select_completed(int nbtot,int nbop,int doflip) {
    int a=0, b=0;
    for(int i=0;i<nv;++i) {
        if (degree[i]>10) return FALSE;
        a+=(degree[i]==4);
        b+=degree[i]>6?degree[i]-6:0;
        if(a>5 || a+b>17) return FALSE;
    }
    return TRUE;
}
