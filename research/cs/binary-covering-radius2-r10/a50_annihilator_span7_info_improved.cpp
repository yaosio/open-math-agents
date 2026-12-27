#include<bits/stdc++.h>
#include<immintrin.h>
using namespace std;using U=__uint128_t;int pc(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}int ctz(U x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}int msb(U x){return (uint64_t)(x>>64)?127-__builtin_clzll((uint64_t)(x>>64)):63-__builtin_clzll((uint64_t)x);}int A[50],r[3],Q[50];long long Hcount,Lcount,skip,enumerated,weightok,parok,sol,caps,analytic,infoClosed,infotrials;map<pair<int,int>,long long>dist;int best=1023;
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
 
 if(!search)continue;if(dim==0)continue;
 if(dim>22 && m<=6){analytic++;continue;}
 vector<U> basis;for(int i=0;i<n;i++)if(!L.row[i])basis.push_back(L.complete(U(1)<<i));assert(basis.size()==dim);
 int cells[128]={};for(int x:F[j])cells[pid[_pext_u32(x^F[j][0],free)]]++;
 U cm[6]={};for(int i=0;i<n;i++)for(int b=0;b<6;b++)if(cells[i]>>b&1)cm[b]|=U(1)<<i;
 int H[128];for(int x=0;x<128;x++){unsigned v=_pdep_u32(x,free);for(int i=0;i<3;i++)if(__builtin_parity(v&r[i]))v^=1u<<(31-__builtin_clz((unsigned)r[i]));H[x]=v;}
 U F_j=0;for(int x:F[j])F_j|=U(1)<<_pext_u32(x^F[j][0],free);
 auto test=[&](U z){if(!z)return;enumerated++;int w=pc(z)*block;if(w>2*m||w<8)return;int v=0;for(int b=0;b<6;b++)v+=(1<<b)*pc(z&cm[b]);if(2*v!=w)return;weightok++;U D=0;for(int x=0;x<128;x++)if(z>>pid[x]&1)D|=U(1)<<x;
 U qd=0,fd=0;for(U a=D;a;a&=a-1){int x=ctz(a);for(U b=a&(a-1);b;b&=b-1)qd^=U(1)<<(x^ctz(b));fd^=sh(F_j,x);}if((fd&~U(1))!=qd)return;parok++;
 vector<int>P;for(int i=0;i<8;i++)if(i!=j)P.insert(P.end(),F[i].begin(),F[i].end());U N=F_j^D;for(U a=N;a;a&=a-1)P.push_back(H[ctz(a)]^F[j][0]);assert(P.size()==50);bitset<1024>cov;for(int i=0;i<50;i++)for(int j=0;j<i;j++)cov[P[i]^P[j]]=1;int h=1023-cov.count();best=min(best,h);if(!h){sol++;for(int x:P)cout<<x<<" ";cout<<endl;}
 };
 if(dim<=22){vector<U>cand{0};for(U b:basis){int m=cand.size();for(int i=0;i<m;i++)cand.push_back(cand[i]^b);}for(U z:cand)test(z);continue;}
 U empty=(n==128?~U(0):(U(1)<<n)-1);for(int x:F[j])empty&=~(U(1)<<pid[_pext_u32(x^F[j][0],free)]);
 U proj[128]={},full[128]={};vector<U>K0,BQ;
 for(U v:basis){U p=v&empty;while(p){int k=msb(p);if(proj[k])p^=proj[k],v^=full[k];else{proj[k]=p;full[k]=v;BQ.push_back(v);break;}}if(!p)K0.push_back(v);}
 int rankQ=BQ.size(),ker=K0.size();U avail=empty;vector<vector<int>>sets;
 while(rankQ){U a[128]={},sel=0;vector<int>L0;int rank=0;for(U z=avail;z;z&=z-1){int i=ctz(z);U w=0;for(int b=0;b<rankQ;b++)if(BQ[b]>>i&1)w|=U(1)<<b;while(w){int p=msb(w);if(a[p])w^=a[p];else{a[p]=w;rank++;sel|=U(1)<<i;L0.push_back(i);break;}}if(rank==rankQ)break;}if(rank<rankQ)break;sets.push_back(L0);avail^=sel;}
 
 auto cost=[&](const vector<vector<int>>&S){if(S.empty())return (long double)1e40;int t=m/(block*S.size());long double v=0;for(auto&I:S){int d=I.size();long double p=1,c=1;for(int i=1;i<=min(t,d);i++){c*=double(d-i+1)/i;p+=c;}v+=p*ldexpl(1,rankQ-d+ker);}return v;};
 long double est=cost(sets);
 if(est>2000000&&rankQ<=43){
   mt19937 gen(1945);vector<int>ord;for(U a=empty;a;a&=a-1)ord.push_back(ctz(a));vector<U>cols(n);for(int i:ord)for(int b=0;b<rankQ;b++)if(BQ[b]>>i&1)cols[i]|=U(1)<<b;
   for(int it=0;it<50;it++){shuffle(ord.begin(),ord.end(),gen);U avail=empty;vector<vector<int>>cand;while(rankQ){U a[128]={},sel=0;int rank=0;vector<int>I;for(int i:ord)if(avail>>i&1){U w=cols[i];while(w){int p=msb(w);if(a[p])w^=a[p];else{a[p]=w;rank++;sel|=U(1)<<i;I.push_back(i);break;}}if(rank==rankQ)break;}if(rank<rankQ)break;cand.push_back(I);avail^=sel;}long double v=cost(cand);if(v<est){est=v;sets=cand;}if(est<=2000000)break;}
   // Disjoint PARTIAL information sets, balance ranks rather than filling first.
   if(est>2000000)for(int count:{3,4})for(int it=0;it<30;it++){shuffle(ord.begin(),ord.end(),gen);vector<vector<int>>cand(count);vector<array<U,128>>a(count);for(auto&v:a)v.fill(0);
    for(int i:ord){vector<int>order(count);iota(order.begin(),order.end(),0);stable_sort(order.begin(),order.end(),[&](int x,int y){return cand[x].size()<cand[y].size();});for(int k:order){U w=cols[i];while(w){int p=msb(w);if(a[k][p])w^=a[k][p];else{a[k][p]=w;cand[k].push_back(i);break;}}if(w)break;}}
    long double v=cost(cand);if(v<est){est=v;sets=cand;}if(est<=2000000)break;
   }
 }
 int t=sets.empty()?0:m/(block*sets.size());
if(est>10000000){caps++;cerr<<"HIGH "<<r[0]<<" "<<r[1]<<" "<<r[2]<<" "<<j<<" dim "<<dim<<" m "<<m<<" infoest "<<(double)est<<" orbit "<<orb<<endl;continue;}
 infoClosed++;vector<U>Kvec{0};for(U b:K0){int m=Kvec.size();for(int i=0;i<m;i++)Kvec.push_back(Kvec[i]^b);}
 for(auto &I:sets){auto V=BQ;int d=I.size();for(int i=0;i<d;i++){int p=i;while(p<rankQ&&!(V[p]>>I[i]&1))p++;assert(p<rankQ);swap(V[i],V[p]);for(int j=0;j<rankQ;j++)if(j!=i&&(V[j]>>I[i]&1))V[j]^=V[i];}vector<U>freevec=Kvec;for(int i=d;i<rankQ;i++){int n=freevec.size();for(int j=0;j<n;j++)freevec.push_back(freevec[j]^V[i]);}
 function<void(int,int,U)>rec=[&](int lo,int depth,U z){for(U k:freevec){infotrials++;test(z^k);}if(depth==t)return;for(int i=lo;i<d;i++)rec(i+1,depth+1,z^V[i]);};rec(0,0,0);}

 }
 }
 for(auto[p,c]:dist)cout<<"rankdouble "<<p.first<<" nullity "<<p.second<<" count "<<c<<endl;cerr<<"H "<<Hcount<<" active L "<<Lcount<<" skip "<<skip<<" enumerated "<<enumerated<<" balanced "<<weightok<<" parity "<<parok<<" caps "<<caps<<" analytic "<<analytic<<" infoClosed "<<infoClosed<<" info trials "<<infotrials<<" best "<<best<<" solutions "<<sol<<endl;
}
