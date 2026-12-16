// Proposal search only. Every final permutation is checked in Python.
#include <bit>
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
#include <unordered_set>
#include <cassert>
using namespace std;
using mask=uint64_t;
struct exchange4{int a,b,c,d;mask exclude;};
int n,m,limit,seed;
struct graph{
  unsigned N[22];
  int degree[22];
  void change(exchange4 v){
    auto [a,b,c,d,f]=v;
    N[a]^=1u<<b; N[b]^=1u<<a;N[c]^=1u<<d;N[d]^=1u<<c;
    int x=(N[a]>>b&1u)?1:-1;
    degree[a]+=x;degree[b]+=x;degree[c]-=x;degree[d]-=x;
  }
  mask hash(){
    mask H=0;
    for(int i=0;i<22;i++){
      mask u=degree[i];
      for(unsigned j=N[i];j;j&=j-1)u+=1ULL<<(4*(degree[countr_zero(j)]-3));
      u*=0x9345672154289071ULL;u^=u>>28;u*=0x1934545790784371ULL;
      H+=u;
    }
    return H;
  }
  bool ok(){
    int p=0,q=0;
    for(int i=0;i<22;i++){
      unsigned z=unsigned(degree[i]-4);
      if(z>3)return false;
      p+=z==3;
      q+=z==0;
    }
    return p<=1&&q+p<=2;
  }
}g;
vector<exchange4> opts;
unordered_set<mask> goal;
void findsets(int k,mask chosen,mask allowed,mask twice,mask used){
    if(g.ok()&&goal.count(g.hash()))cout<<chosen<<'\n';
    if(k==limit)return;
    for(;allowed;){
      int j=countr_zero(allowed);allowed&=allowed-1;
      auto v=opts[j];unsigned d=(1u<<v.a)|(1u<<v.b);
      if((d&twice)!=0)continue;
      g.change(v);
      findsets(k+1,chosen|(1ULL<<j),allowed&~v.exclude,twice|(d&used),used|d);
      g.change(v);
    }
}
int main(int argc,char **argv){
  limit=atoi(argv[1]);seed=atoi(argv[2]);
  int i;while(cin>>i){
    graph h;
    for(int j=0;j<22;j++){
      cin>>h.N[j];h.degree[j]=popcount(h.N[j]);
    }
    goal.insert(h.hash());
    if(i==seed)g=h;
  }
  unsigned D=0;
  for(int j=0;j<22;j++){
    if(g.degree[j]==5)D|=(1u<<j);
    assert(g.degree[j]==5||g.degree[j]==6);
    for(int k=j+1;k<22;k++)if(g.N[j]>>k&1u){
       unsigned t=g.N[j]&g.N[k];assert(popcount(t)==2);int c=countr_zero(t),d=countr_zero(t&(t-1));
       opts.push_back({j,k,c,d,0});
    }
  }
  assert(opts.size()==60);
  for(auto &v:opts)for(int j=0;j<60;j++){
    auto w=opts[j];
    if(((w.a==v.a||w.a==v.b)&&(w.b==v.c||w.b==v.d))||
       ((w.b==v.a||w.b==v.b)&&(w.a==v.c||w.a==v.d))||
       (w.c==v.c&&w.d==v.d))v.exclude|=1ULL<<j;
  }
  findsets(0,0,(1ULL<<60)-1,0,D);return 0;
}
