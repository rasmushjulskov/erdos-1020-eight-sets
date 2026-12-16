// Recompute the profiles of the actual sets for the six finite inequalities.
// The inputs specify the profile indices, restricted queries and lift patterns.
#ifdef NDEBUG
#error Enable assertions for the recount
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using bits=uint64_t;
using edge=array<int,8>;
constexpr int n=33,np=18729;
constexpr bits one=1;
int cap[11]={1,1,1,4,4,4,4,4,4,4,2};
int startp[11],radix[n],idx[1875000],lo[1<<16],hi[1<<17];
bits after(bits x){
    bits l=x&-x,y=x+l;
    return y|(((x^y)>>2)/l);
}
int code(bits x){
    int c=0;
    for(;x;x&=x-1)c+=radix[__builtin_ctzll(x)];
    return c;
}
int profile(bits x){
    int v=idx[lo[x&0xffff]+hi[x>>16]];
    assert(v>=0);
    return v;
}
edge unpack(bits x){
    edge a{};
    for(int& v:a){assert(x);v=__builtin_ctzll(x)+1;x&=x-1;}
    assert(!x);return a;
}
bool before(const edge&a,const edge&b){
    for(int i=0;i<8;i++)if(a[i]>b[i])return false;
    return true;
}
bool blocked(const edge&a,const edge&b){
    // Merge ordered occurrences of a and b, test all three multiplicity pairs in one pass.
    int u=0,v=0,mask=7;
    while(mask && (u<8 || v<8)){
        int t=min(u==8?99:a[u],v==8?99:b[v]);
        u+=u!=8&&a[u]==t; v+=v!=8&&b[v]==t;
        if(u+3*v>t)mask&=6;
        if(2*(u+v)>t)mask&=5;
        if(3*u+v>t)mask&=3;
    }
    return mask;
}
const edge P={7,11,12,16,20,21,23,27},Q={7,9,10,13,16,19,23,30},X={5,8,9,12,16,20,24,28};
struct query {edge t; int count=0;};
array<int,9> stat[np];
vector<int> byindex[np];
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int power=1,pos=0;
    for(int j=0;j<11;j++){
        startp[j]=pos;
        for(int z=0;z<cap[j];z++)radix[pos++]=power;
        power*=cap[j]+1;
    }
    assert(pos==n && power==1875000);
    fill_n(idx,power,-1);
    for(int i=0;i<np;i++){int c;cin>>c;assert(c>=0&&c<power&&idx[c]==-1);idx[c]=i;}
    for(bits x=0;x<(one<<16);x++)lo[x]=code(x);
    for(bits x=0;x<(one<<17);x++)hi[x]=code(x<<16);
    int nq;cin>>nq;vector<query> queries(nq);
    for(int j=0;j<nq;j++){
        int i;cin>>i;assert(0<=i&&i<np);
        byindex[i].push_back(j);for(auto& x:queries[j].t)cin>>x;
    }
    for(bits s=255;s<(one<<n);s=after(s)){
        auto a=unpack(s);int i=profile(s);auto&v=stat[i];
        v[0]++;v[1]+=before(a,P);v[2]+=blocked(a,P);
        v[3]+=before(P,a);v[4]+=before(a,Q);v[5]+=blocked(a,Q);
        v[6]+=before(P,a)||before(Q,a);v[7]+=before(a,X);v[8]+=before(X,a);
        if(!before(P,a)&&!before(Q,a))
          for(int j:byindex[i])queries[j].count+=before(queries[j].t,a);
    }
    for(auto& row:stat){for(auto x:row)cout<<x<<' ';cout<<'\n';}
    for(auto& q:queries)cout<<q.count<<' ';cout<<'\n';
    int nm;cin>>nm;
    long long total=0;
    for(int it=0;it<nm;it++){
        char kind;cin>>kind;
        int g=(kind=='R'||kind=='M')?1:2, r=8-g;
        int nc=4*g,nmks=(kind=='D'||kind=='I')?6:3;
        int rem[11];copy_n(cap,11,rem);
        int blocks[14],p[14];bits used=0;
        for(int j=0;j<nc+nmks;j++){
            int b;cin>>b;assert(0<=b&&b<11&&rem[b]>0);blocks[j]=b;
            p[j]=startp[b]+(--rem[b]);
            if(j<nc)used|=one<<p[j];
        }
        assert(__builtin_popcountll(used)==nc);
        for(int j=0;j<nc;j++)if(j%4!=3)assert(blocks[j]<blocks[(j/4)*4+3]);
        bits free[n];int m=0;
        for(int j=0;j<n;j++)if(!(used>>j&1))free[m++]=one<<j;
        assert(m==4*r+1);
        // Iterate in the space of subsets of W, with two lookups to unpack each individual set.
        bits left[1<<15],right[1<<15];int sz=m/2;
        left[0]=right[0]=0;
        for(int h=1;h<(1<<sz);h++)left[h]=left[h&(h-1)]|free[__builtin_ctz(h)];
        for(int h=1;h<(1<<(m-sz));h++)right[h]=right[h&(h-1)]|free[sz+__builtin_ctz(h)];
        array<int,np> counts{};int ct=0;
        for(bits y=(one<<r)-1;y<(one<<m);y=after(y)){
            bits u=left[y&((one<<sz)-1)]|right[y>>sz],z=u;
            int orders[4]={},d=0;
            for(int j=0;j<g;j++){
                int mark=nc+(kind=='H'?0:3*j),hits=0;
                for(int h=0;h<3;h++)if(u>>p[mark+h]&1){
                    hits++;z|=one<<p[4*j+h];
                    if(kind!='M'&&kind!='D')break;
                }
                if(!hits)z|=one<<p[4*j+3];
                for(int h=1;h<hits;h++)orders[d++]=startp[blocks[4*j+3]];
            }
            // Reverse deadline order on purpose. Consecutive truncations commute whenever
            // there is enough supply before each cutoff. Also verify the actual forward order.
            bits z2=z;
            sort(orders,orders+d);
            for(int j=0;j<d;j++){
                bits early=z&((one<<orders[j])-1),late=z2&((one<<orders[d-1-j])-1);
                assert(early&&late);
                z^=one<<(63-__builtin_clzll(early)); z2^=one<<(63-__builtin_clzll(late));
            }
            assert(z==z2&&__builtin_popcountll(z)==8);
            counts[profile(z)]++;ct++;
        }
        assert(ct==(g==1?1560780:177100));
        total+=ct;
        for(int i=0;i<np;i++)if(counts[i])cout<<i<<' '<<counts[i]<<' ';
        cout<<'\n';
    }
    assert(cin);cerr<<"Counted "<<nm<<" lifts, "<<total<<" inputs, "<<nq<<" partial queries\n";
}
