#define main initial_program
#include "cover.cpp"
#undef main
#include <fstream>
using MS=vector<mask>;
using Families=vector<MS>;
mask forbid[60],at[22],twice;
int target;long long calls;
unordered_set<mask> seen;
void explore(mask used,mask blocked,mask twice,mask one,const Families& L){
 if(!seen.insert(used).second)return;
 ++calls;
 if(calls>10000000)exit(0);
 Families K;
 size_t best=100000;int j=-1;
 for(const auto&t:L){
   MS row;
   bool covered=false;
   for(mask s:t){
     if(s&blocked||popcount(used|s)>target)continue;
     s&=~used;
     if(!s){covered=true;break;}
     bool ok=true;mask z=twice,u=one;
     for(mask a=s;a;a&=a-1){
       auto v=opts[countr_zero(a)];
       mask w=(1u<<v.a)|(1u<<v.b);
       if(w&z){ok=false;break;}z|=(u&w);u|=w;
     }
     if(ok)row.push_back(s);
   }
   if(covered)continue;
   if(row.empty())return;
   if(row.size()<best){best=row.size();j=K.size();}
   K.push_back(move(row));
 }
 if(j<0){
    cout<<"cover "<<used<<' '<<popcount(used)<<" calls "<<calls<<endl;
    if(popcount(used)<target)target=popcount(used);
    return;
 }
 MS next=move(K[j]);K.erase(K.begin()+j);
 sort(next.begin(),next.end(),[](auto a,auto b){return popcount(a)<popcount(b);});
 MS done;
 for(mask s:next){
   if(popcount(used|s)>target||any_of(done.begin(),done.end(),[&](mask u){return (s&u)==u;}))continue;
   done.push_back(s);
   mask b=blocked,z=twice,u=one;
   for(mask a=s;a;a&=a-1){
     int i=countr_zero(a);auto v=opts[i];b|=forbid[i];mask w=(1u<<v.a)|(1u<<v.b);z|=u&w;u|=w;
   }
   explore(used|s,b,z,u,K);
 }
}
int main(int argc,char **argv){
  target=atoi(argv[1]);seed=atoi(argv[2]);int cap=atoi(argv[3]);
  ifstream file("in.txt");
  int i;while(file>>i){
    graph h;
    for(int j=0;j<22;j++){file>>h.N[j];h.degree[j]=popcount(h.N[j]);}
    if(i==seed)g=h;
  }
  mask D=0;
  for(int j=0;j<22;j++){
    if(g.degree[j]==5)D|=(1u<<j);
    assert(g.degree[j]==5||g.degree[j]==6);
    for(int k=j+1;k<22;k++)if(g.N[j]>>k&1u){
       unsigned t=g.N[j]&g.N[k];assert(popcount(t)==2);int c=countr_zero(t),d=countr_zero(t&(t-1));
       opts.push_back({j,k,c,d,0});
    }
  }
  for(int i=0;i<60;i++)for(int j=0;j<60;j++){
    auto v=opts[i];auto w=opts[j];
    if(i!=j&&(((w.a==v.a||w.a==v.b)&&(w.b==v.c||w.b==v.d))||
       ((w.b==v.a||w.b==v.b)&&(w.a==v.c||w.a==v.d))||
       (w.c==v.c&&w.d==v.d)))forbid[i]|=1ULL<<j;
  }
  Families X;
  while(cin>>i>>n){
    MS r;mask a;
    for(int j=0;j<n;j++){cin>>a;if(popcount(a)<=cap)r.push_back(a);}
    X.push_back(r);
  }
  explore(0,0,0,D,X);
  cerr<<calls<<" nodes"<<endl;
}
