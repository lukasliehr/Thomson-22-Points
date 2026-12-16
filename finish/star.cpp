// Second rank pass. Reuse the primary integer verifier. For each proposed
// X charge edge minima jointly, splitting half of each edge at each endpoint.
#define SHARED
#include "../spectral/spectral.cpp"
#include <iostream>
#include <string>
using namespace std;
namespace {
Table strong,weak;
struct Stars {
    int D[N]{},ids[P]{},edge[N][10]{},a[N]{},id[N][N]{};
    struct Choice{int count,mask;};
    vector<Choice> allowed[N];
    explicit Stars(const Graph &g){
        for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++){
            int t=g[k]-table.curves.data();ids[k]=t;id[i][j]=id[j][i]=k;
            if(t<1024)continue;
            a[i]|=1<<j;a[j]|=1<<i;
            edge[i][D[i]++]=j;edge[j][D[j]++]=i;
        }
        for(int i=0;i<N;i++){
            int b=0;
            for(int j=0;j<D[i];j++)if(D[edge[i][j]]!=4)b|=1<<j;
            for(int s=b;;s=(s-1)&b){
                int r=__builtin_popcount(s),d=D[i]-r;
                if(d>=4&&d<=7&&r<=d&&(d!=7||r<=1)&&(d!=6||r<=3)){
                    int m=0;bool ok=true;
                    for(int t=s;t;t&=t-1){
                        int j=edge[i][__builtin_ctz(t)];
                        if(m&a[j]){ok=false;break;}m|=1<<j;
                    }
                    if(ok)allowed[i].push_back({r,s});
                }
                if(!s)break;
            }
        }
    }
    I gain(const Graph&g,const Mat &x)const{
        constexpr I INF=I(1)<<59;
        I cost[P]{},extra=0;
        for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++)if(ids[k]>=1024){
            if(!(abs(x[i][j])<=64))return 0;
            I t=llround(x[i][j]*UNIT);
            int h=ids[k];
            I u=strong.curves[h].minimum(t);
            I v=weak.curves[h].nodes.empty()?u:weak.curves[h].minimum(t);
            I orig=g[k]->minimum(t);
            assert(abs(u)<(I(1)<<48)&&abs(v)<(I(1)<<48)&&abs(orig)<(I(1)<<48));
            extra+=u-orig;cost[k]=v-u;
        }
        // Dropping consistency between choices at opposite ends is a relaxation.
        I dp[13][6];for(auto &u:dp)for(I &v:u)v=INF;dp[0][0]=0;
        for(int i=0;i<N;i++){
            I best[6];fill_n(best,6,INF);
            for(auto [r,mask]:allowed[i]){
                I val=0;
                for(int s=mask;s;s&=s-1)val+=cost[id[i][edge[i][__builtin_ctz(s)]]];
                best[r]=min(best[r],val);
            }
            I next[13][6];for(auto &u:next)for(I &v:u)v=INF;
            for(int r=0;r<=5;r++)if(best[r]<INF){
                int h=(D[i]-r==4||D[i]-r==7);
                for(int w=0;w<=12-r;w++)for(int l=0;l<=5-h;l++)if(dp[w][l]<INF){
                    next[w+r][l+h]=min(next[w+r][l+h],dp[w][l]+best[r]);
                }
            }
            for(int w=0;w<=12;w++)copy_n(next[w],6,dp[w]);
        }
        I val=INF;
        for(int w=0;w<=12;w+=2)for(int v=0;v<=5-(w<=2);v++)val=min(val,dp[w][v]);
        if(val==INF)return INF;
        return max(I(0),extra+(val>>1));
    }
};
int joint(const Graph &g,int iters){
    Stars data(g);
    Mat x{},prev{};
    for(int i=0,k=0;i<N;++i){
        x[i][i]=1;
        for(int j=i+1;j<N;++j)x[i][j]=x[j][i]=g[k++]->initial;
    }
    prev=x;
    constexpr int LWORK=1280;
    double work[LWORK],ev[N];
    for(int it=0;it<iters;++it){
        Mat u=x;
        int info;
        dsyev_("V","U",&N,u[0].data(),&N,ev,work,&LWORK,&info,1,1);
        if(info!=0)return 0;
        double shift=(22-ev[N-1]-ev[N-2]-ev[N-3])/3;
        if(it==0||it==4||it==9||it==15||it==23||it==32||it==48||it==65||it+1==iters){
            I gain=data.gain(g,x);
            if(gain==(I(1)<<59))return 1;
            table.base+=gain;
            bool ok=candidate(g,x,u,shift,0);
            table.base-=gain;
            if(ok)return it+2;
        }
        for(int i=0,k=0;i<N;++i)for(int j=i;j<N;++j){
            double q=0;
            for(int p=N-3;p<N;++p)q+=(ev[p]+shift)*u[p][i]*u[p][j];
            double t=x[i][j]-step*q;
            double v=(i==j?t+step:g[k++]->prox(t));
            x[i][j]=x[j][i]=v+.6*(v-prev[i][j]);
            prev[i][j]=v;
        }
    }
    return 0;
}
}
int main(int argc,char**argv){
    assert(argc==5);
    string suffix=string(argv[1])+".txt";
    table.read(("joint"+suffix).c_str());strong.read(("strong"+suffix).c_str());weak.read(("weak"+suffix).c_str());
    assert(table.base==strong.base&&table.base==weak.base&&table.inv_eta==strong.inv_eta&&table.inv_eta==weak.inv_eta);
    ifstream in(argv[2],ios::binary); ofstream out(argv[3],ios::binary);
    int iters=stoi(argv[4]);assert(iters>0&&iters<250&&in&&out);
    unsigned char buf[41];unsigned long count=0,hist[256]={};
    while(in.read((char*)buf,41)){
        int k=joint(decode(buf),iters); count++;hist[k]++;
        if(!k)out.write((char*)buf,41);
    }
    out.flush();assert(out.good()&&in.eof()&&in.gcount()==0);
    for(int i=1;i<=iters+1;i++)if(hist[i])cout<<"code "<<i<<" removed "<<hist[i]<<"\n";
    cout<<"records "<<count<<" removed "<<count-hist[0]<<" remain "<<hist[0]<<endl;
}
