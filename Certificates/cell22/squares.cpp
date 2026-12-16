// Expand a homogeneous sum of squares plus the linear sphere identities.
// This file has no floating-point operations.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif

using namespace std;
using i32=int32_t;
using i64=int64_t;
using i128=__int128_t;
constexpr int n=66,h=n*(n+1)/2,m=n+h,v=22;
int choose(int a,int b) {
    int t=1;
    for(int j=1;j<=b;j++) t=t*(a-j+1)/j;
    return t;
}
int count(int degree) { return choose(n+degree-1,degree); }
void print(i128 u) {
    assert(u>=0);
    if(u>=10) print(u/10);
    cout<<int(u%10);
}
vector<i128> C[5];
// The rank of the sorted index tuple in colexicographic order.
template<int d> void add(array<int,d> p,i128 c) {
    sort(p.begin(),p.end());
    int k=0;
    for(int i=0;i<d;i++) {
        assert(0<=p[i] && p[i]<n);
        k+=choose(p[i]+i,i+1);
    }
    assert(0<=k && k<count(d));
    C[d][k]+=c;
}
array<int,2> edge[h];
void product(int a,int b,i128 c) {
    if(a>b) swap(a,b);
    if(b<n) return add<2>({a,b},c);
    auto [i,j]=edge[b-n];
    if(a<n) return add<3>({a,i,j},c);
    auto [k,l]=edge[a-n];
    add<4>({i,j,k,l},c);
}
vector<i32> readmat(int rows,int cols,bool triangle) {
    vector<i32> A(rows*cols);
    for(int i=0;i<rows;i++){
        int j=triangle?i:0;
        cin.read(reinterpret_cast<char*>(A.data()+cols*i+j),sizeof(i32)*(cols-j));
        assert(cin.good());
    }
    return A;
}
vector<i64> gram(const vector<i32>& B,int s) {
    // Every partial sum is bounded by the geometric mean of the
    // squared column norms. This includes SIMD reassociations.
    for(int j=0;j<s;j++) {
        i128 q=0;
        for(int i=0;i<=j;i++) q+=i128(B[i*s+j])*B[i*s+j];
        assert(q<(i128(1)<<63));
    }
    vector<i64> G(s*s);
    for(int j=0;j<s;j++) {
        auto row=G.data()+j*s;
        for(int i=0;i<=j;i++) {
            const auto b=B.data()+i*s;
            i64 a=b[j];
            for(int k=j;k<s;k++) row[k]+=a*b[k];
        }
    }
    return G;
}
int main() {
    ios::sync_with_stdio(false);
    assert(*reinterpret_cast<const unsigned char*>(&n)==n);
    for(int i=0,p=0;i<n;i++) for(int j=0;j<=i;j++) edge[p++]={i,j};
    for(int d=2;d<=4;d++) C[d].resize(count(d));
    auto B=readmat(m,m,true), H=readmat(n,n,true);
    auto L=readmat(v,m,false), N=readmat(v,m,false);
    i128 NN=0;
    for(auto z:N) NN+=i128(z)*z;
    print(NN);cout<<'\n';
    auto G=gram(B,m);
    auto R=gram(H,n);
    for(int i=0;i<m;i++) for(int j=i;j<m;j++) product(i,j,i128(i==j?1:2)*G[i*m+j]);
    for(int i=0;i<n;i++) for(int j=i;j<n;j++){
        i128 c=i128(i==j?1:2)*R[i*n+j];
        add<2>({i,j},c);
        for(int k=0;k<n;k++) add<4>({i,j,k,k},-c);
    }
    for(int a=0;a<v;a++) for(int i=0;i<m;i++) if(L[a*m+i]!=0) {
        i128 l=i128(2)*L[a*m+i];
        for(int j=0;j<m;j++) product(i,j,l*N[a*m+j]);
    }
    // Read the polynomial at scale 2^54, rounded on the Arb side.
    int nterms=0;
    cin>>nterms;
    assert(cin.good() && 0<=nterms && nterms<=1000000);
    for(int k=0;k<nterms;k++) {
        int d,a,b,c,e;
        i64 x;
        cin>>d>>x>>a>>b;
        if(d==2) add<2>({a,b},-i128(x));
        else if(d==3) { cin>>c; add<3>({a,b,c},-i128(x)); }
        else { assert(d==4); cin>>c>>e; add<4>({a,b,c,e},-i128(x)); }
        assert(cin.good());
    }
    string extra;assert(!(cin>>extra));
    // Each pre-charge coefficient fits in 128 bits, even for malformed
    // arrays, by the number and size of the terms (< 2^100).
    for(int d=2;d<=4;d++){
        i128 t=0;
        for(auto x:C[d]) {
            if(x<0) x=-x;
            assert(x<(i128(1)<<52));
            t+=(x+1)*(x+1);
        }
        print(t);cout<<'\n';
    }
}
