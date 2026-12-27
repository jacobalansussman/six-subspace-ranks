// Exact double description with incidence masks and a subset query index.
// Reads n m and m homogeneous integer rows in dimension n, starting in the nonnegative orthant.
#include <iostream>
#include <algorithm>
#include <array>
#include <vector>
#include <numeric>
#include <cassert>
#include <cstdint>
#include <limits>
using namespace std;
using Word=uint64_t;
using Mask=__uint128_t;
using Int=int64_t;
constexpr int maxdim=31;
struct Ray{Mask active;array<Int,maxdim>x;};
static int n;
static int weight(Mask a){return __builtin_popcountll(Word(a))+__builtin_popcountll(Word(a>>64));}
static int low(Mask a){return Word(a)?__builtin_ctzll(Word(a)):64+__builtin_ctzll(Word(a>>64));}
static void check(Int x){ if(x>10000000LL||x< -10000000LL)abort(); }
// A binary search tree split by active inequalities. Store bits absent everywhere.
struct Node{
    Mask possible, bit;
    int left,right,first,count;
};
vector<Node> nodes; vector<Mask> data0;
static int make_index(int i,int j,Mask rest) {
    Mask u=0,a=-1;
    for(int h=i;h<j;h++)u|=data0[h],a&=data0[h];
    int id=nodes.size();nodes.push_back({u,0,-1,-1,i,j-i});
    if(j-i<=10)return id;
    rest &= u^a;assert(rest);
    // Find a balanced split from a small sample.
    Mask bit=0;int err=10000,tests=0;
    for(Mask c=rest;c&&tests++<12;c&=c-1){
        Mask b=c&-c;
        int cnt=0,k=min(30,j-i);
        for(int h=0;h<k;h++)cnt+=bool(data0[i+h*(j-i)/k]&b);
        if(abs(2*cnt-k)<err){err=abs(2*cnt-k);bit=b;}
    }
    int mid=partition(data0.begin()+i,data0.begin()+j,[bit](Mask x){return !(x&bit);})-data0.begin();
    int l=make_index(i,mid,rest^bit),r=make_index(mid,j,rest^bit);
    nodes[id].left=l;nodes[id].right=r;nodes[id].bit=bit;
    return id;
}
static bool third(int id,Mask common,Mask a,Mask b){
    const Node &q=nodes[id];
    if(common&~q.possible)return false;
    if(!q.bit){
        for(int i=q.first;i<q.first+q.count;i++){
            Mask m=data0[i];
            if(m!=a&&m!=b&&(common&~m)==0)return true;
        }
        return false;
    }
    return third(q.right,common,a,b)||(!(common&q.bit)&&third(q.left,common,a,b));
}
int main(){
    int m;
    if(!(cin>>n>>m)||n<3||n>maxdim||m<1||n+m>128)return 1;
    vector<Ray> V;
    for(int i=0;i<n;i++){
        Ray r{};r.active=((Mask(1)<<n)-1)^(Mask(1)<<i);r.x[i]=1;V.push_back(r);
    }
    vector<array<Int,maxdim>> A(m); 
    for(auto&h:A)for(int i=0;i<n;i++)if(!(cin>>h[i])||h[i]>10||h[i]<-10)return 2;
    for(int k=0;k<m;k++){ 
        int best=-1;long long opt=-1;
        for(int j=k;j<m;j++){
            long long pos=0,neg=0;
            for(auto &r:V){ Int d=0;for(int i=0;i<n;i++)d+=A[j][i]*r.x[i];if(d>0)pos++;if(d<0)neg++;}
            long long cost=pos*neg;if(best<0||cost<opt){best=j;opt=cost;}
        }
        swap(A[k],A[best]);
        Int f[maxdim];
        for(int i=0;i<n;i++){f[i]=A[k][i];}
        Mask bit=Mask(1)<<(k+n);
        vector<Ray>N;
        vector<pair<int,Int>> positive,negative;
        for(int i=0;i<int(V.size());i++){
            Ray r=V[i];Int d=0;
            for(int j=0;j<n;j++)d+=f[j]*r.x[j];
            if(d==0)r.active|=bit;
            if(d>=0)N.push_back(r);
            if(d>0)positive.emplace_back(i,d);
            if(d<0)negative.emplace_back(i,d);
        }
        if(!negative.empty()){
            data0.clear();nodes.clear();
            for(auto &v:V)data0.push_back(v.active);
            make_index(0,V.size(),-1);
            for(auto [i,d]:positive)for(auto [h,e]:negative){
                auto &x=V[i];auto &y=V[h];Mask common=x.active&y.active;
                if(weight(common)<n-2||third(0,common,x.active,y.active))continue;
                Ray r{};r.active=common|bit;Int g=0;
                for(int j=0;j<n;j++){ r.x[j]=d*y.x[j]-e*x.x[j];g=gcd(g,r.x[j]); }
                assert(g>0);
                for(int j=0;j<n;j++){r.x[j]/=g;check(r.x[j]);}
                N.push_back(r);
            }
        }
        V.swap(N);
    }
    for(auto &r:V){
        for(int i=0;i<n;i++)cout<<r.x[i]<<' ';
        cout<<'\n';
    }
}
