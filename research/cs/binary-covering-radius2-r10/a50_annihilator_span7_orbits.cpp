#include<bits/stdc++.h>
#include<immintrin.h>
using namespace std;using U=__uint128_t;int pc(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}int ctz(U x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}int msb(U x){return (uint64_t)(x>>64)?127-__builtin_clzll((uint64_t)(x>>64)):63-__builtin_clzll((uint64_t)x);}int A[50],r[3],Q[50];long long Hcount,Lcount,skip,enumerated,weightok,parok,sol,caps;map<pair<int,int>,long long>dist;int best=1023;
struct Lin{U row[128]={};int rank=0;void add(U v){while(v){int p=msb(v);if(row[p])v^=row[p];else{row[p]=v;rank++;return;}}}void join(const Lin&b){for(U v:b.row)if(v)add(v);}U complete(U x)const{for(int i=0;i<128;i++)if(row[i]&&(pc(row[i]&x)&1))x^=U(1)<<i;return x;}};
U sh(U x,int a){U p=0;for(;x;x&=x-1)p|=U(1)<<(ctz(x)^a);return p;}
int main(int argc,char**argv){bool search=argc>1;for(int&i:A)cin>>i;ifstream f("a50-ann7-orbits.txt");while(f>>r[0]){for(int j=1;j<3;j++)f>>r[j];int target;long long orb;f>>target>>orb;Hcount++;unsigned piv=0;for(int j=0;j<3;j++)piv|=1u<<(31-__builtin_clz((unsigned)r[j]));unsigned free=1023^piv;assert(__builtin_popcount(free)==7);vector<int>F[8];
 for(int x:A){int z=0;for(int j=0;j<3;j++)z|=__builtin_parity(x&r[j])<<j;F[z].push_back(x);}
 unsigned K[7]={};int k=0;for(auto&v:F)if(v.size()==2){unsigned x=_pext_u32(v[0]^v[1],free);while(x){int j=31-__builtin_clz(x);if(K[j])x^=K[j];else{K[j]=x;k++;break;}}}
 int block=1<<k,n=128/block;unsigned kp=0;for(int j=0;j<7;j++)if(K[j])kp|=1u<<j;
 int pid[128];for(unsigned x=0;x<128;x++){unsigned z=x;for(int j=6;j>=0;j--)if(K[j]&&(z>>j&1))z^=K[j];pid[x]=_pext_u32(z,127^kp);}
 Lin B[8],mom;U par[8]={};for(int i=0;i<8;i++)if(!F[i].empty()){for(int x:F[i])par[i]^=U(1)<<pid[_pext_u32(x^F[i][0],free)];for(int d=0;d<n;d++)B[i].add(sh(par[i],d));}
 // Moment constraints for Delta (degree<=2 in H coordinates).
 if(k<3){U m[29]={};for(int x=0;x<128;x++){int d=pid[x];m[0]^=U(1)<<d;for(int i=0;i<7;i++)if(x>>i&1)m[1+i]^=U(1)<<d;int j=8;for(int a=0;a<7;a++)for(int b=a+1;b<7;b++,j++)if((x>>a&1)&&(x>>b&1))m[j]^=U(1)<<d;}for(U v:m)mom.add(v);}
 for(int j=target;j<=target;j++){int m=F[j].size();if(m<4||block>2*m){skip++;continue;}Lcount++;Lin L=mom;for(int i=0;i<8;i++)if(i!=j)L.join(B[i]);int dim=n-L.rank;dist[{k,dim}]++;
 if(!search)continue;if(dim>22){cerr<<"HIGH "<<r[0]<<" "<<r[1]<<" "<<r[2]<<" "<<j<<" dim "<<dim<<" orbit "<<orb<<endl;caps++;continue;} if(dim==0)continue;
 vector<U> basis;for(int i=0;i<n;i++)if(!L.row[i])basis.push_back(L.complete(U(1)<<i));assert(basis.size()==dim);
 int cells[128]={};for(int x:F[j])cells[pid[_pext_u32(x^F[j][0],free)]]++;
 // Only perform full parity check after exact balance. Rebuild H direction vectors.
 int H[128];for(int x=0;x<128;x++){unsigned v=_pdep_u32(x,free);for(int i=0;i<3;i++)if(__builtin_parity(v&r[i]))v^=1u<<(31-__builtin_clz((unsigned)r[i]));H[x]=v;}
 U F_j=0;for(int x:F[j])F_j|=U(1)<<_pext_u32(x^F[j][0],free);
 vector<U>cand{0};for(U b:basis){int m=cand.size();for(int i=0;i<m;i++)cand.push_back(cand[i]^b);}for(U z:cand){if(!z)continue;enumerated++;int w=pc(z)*block;if(w>2*m||w<8)continue;int v=0;for(U a=z;a;a&=a-1)v+=cells[ctz(a)];if(2*v!=w)continue;weightok++;U D=0;for(int x=0;x<128;x++)if(z>>pid[x]&1)D|=U(1)<<x;
 // Q(Delta)=F_j*Delta at nonzero positions, since all other fibers annihilate it.
 U qd=0,fd=0;for(U a=D;a;a&=a-1){int x=ctz(a);for(U b=a&(a-1);b;b&=b-1)qd^=U(1)<<(x^ctz(b));fd^=sh(F_j,x);}if((fd&~U(1))!=qd)continue;parok++;
 vector<int>P;for(int i=0;i<8;i++)if(i!=j)P.insert(P.end(),F[i].begin(),F[i].end());U N=F_j^D;for(U a=N;a;a&=a-1)P.push_back(H[ctz(a)]^F[j][0]);assert(P.size()==50);bitset<1024>cov;for(int i=0;i<50;i++)for(int j=0;j<i;j++)cov[P[i]^P[j]]=1;int h=1023-cov.count();best=min(best,h);if(!h){sol++;for(int x:P)cout<<x<<" ";cout<<endl;}
 }
 }
 }
 for(auto[p,c]:dist)cout<<"rankdouble "<<p.first<<" nullity "<<p.second<<" count "<<c<<endl;cerr<<"H "<<Hcount<<" active L "<<Lcount<<" skip "<<skip<<" enumerated "<<enumerated<<" balanced "<<weightok<<" parity "<<parok<<" caps "<<caps<<" best "<<best<<" solutions "<<sol<<endl;
}
