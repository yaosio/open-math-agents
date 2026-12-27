#include<bits/stdc++.h>
#include<immintrin.h>
using namespace std;using U=uint64_t;using B=bitset<1024>;int R[1024],g[1024],M;struct A{int id,n,M;vector<int>Q,xs;};
vector<U> project(const A&a,int v,U mask,long long&trials){vector<int>P;for(int x:a.Q)if(x<(x^v))P.push_back(x);assert(P.size()==64);vector<int>ids;for(int j=0;j<a.n;j++)if(mask>>j&1)ids.push_back(j);int n=ids.size();if(n>25)throw runtime_error(" projection cap");
 alignas(32) uint8_t base[64],D[64][64],Dneg[64][64];for(int x=0;x<64;x++)base[x]=(R[P[x]]+R[P[x]^v])%3;
 for(int i=0;i<n;i++)for(int x=0;x<64;x++){int b=-g[a.xs[ids[i]]]*(1-2*__builtin_parity(P[x]&a.xs[ids[i]]));D[i][x]=(b+3)%3;Dneg[i][x]=(3-b)%3;}
 __m256i a0=_mm256_load_si256((__m256i*)base),a1=_mm256_load_si256((__m256i*)(base+32));auto two=_mm256_set1_epi8(2),three=_mm256_set1_epi8(3),zero=_mm256_setzero_si256();
 auto add=[&](__m256i x,__m256i y){auto z=_mm256_add_epi8(x,y);return _mm256_sub_epi8(z,_mm256_and_si256(_mm256_cmpgt_epi8(z,two),three));};
 auto mass=[&](){__m256i t=_mm256_add_epi64(_mm256_sad_epu8(a0,zero),_mm256_sad_epu8(a1,zero));alignas(32) uint64_t s[4];_mm256_store_si256((__m256i*)s,t);return s[0]+s[1]+s[2]+s[3];};
 vector<U>out;U sub=0;trials+=1ULL<<n;
 if(mass()<=a.M)out.push_back(0);
 for(U i=1;i<(1ULL<<n);i++){int j=__builtin_ctzll(i);auto*p=(sub>>ids[j]&1)?Dneg[j]:D[j];sub^=1ULL<<ids[j];a0=add(a0,_mm256_load_si256((__m256i*)p));a1=add(a1,_mm256_load_si256((__m256i*)(p+32)));if(mass()<=a.M)out.push_back(sub);}
 return out;
}

struct Vec{__m256i v[4];};
Vec add(Vec x,Vec y){Vec z;auto two=_mm256_set1_epi8(2),three=_mm256_set1_epi8(3);for(int i=0;i<4;i++){auto r=_mm256_add_epi8(x.v[i],y.v[i]);z.v[i]=_mm256_sub_epi8(r,_mm256_and_si256(_mm256_cmpgt_epi8(r,two),three));}return z;}
Vec load(const uint8_t*p){Vec v;for(int i=0;i<4;i++)v.v[i]=_mm256_loadu_si256((const __m256i*)(p+32*i));return v;}
int mass(Vec x){auto zero=_mm256_setzero_si256();__m256i sum=zero;for(int i=0;i<4;i++)sum=_mm256_add_epi64(sum,_mm256_sad_epu8(x.v[i],zero));alignas(32) uint64_t s[4];_mm256_store_si256((__m256i*)s,sum);return s[0]+s[1]+s[2]+s[3];}
struct Rec{U bits;Vec delta;array<uint8_t,64> proj;};
vector<Rec> records(const A&a,const vector<U>&bits,U exclude,int v){vector<Rec>out;int jx[1024];fill(jx,jx+1024,-1);for(int j=0;j<128;j++)jx[a.Q[j]]=j;for(U b:bits){uint8_t r[128],part[128];for(int j=0;j<128;j++){int p=R[a.Q[j]],d=0;for(int i=0;i<a.n;i++)if(b>>i&1){int x=g[a.xs[i]]*(1-2*__builtin_parity(a.Q[j]&a.xs[i]));p+=x;if(!(exclude>>i&1))d+=x;}r[j]=(p%3+3)%3;part[j]=(d%3+3)%3;}
 Rec z;z.bits=b;z.delta=load(part);int k=0;for(int j=0;j<128;j++)if(a.Q[j]<(a.Q[j]^v))z.proj[k++]=(r[j]+r[jx[a.Q[j]^v]])%3;assert(k==64);out.push_back(z);}return out;}
int pairMin[81];int main(int argc,char**argv){fill(pairMin,pairMin+81,1000);for(int h=0;h<81;h++){int r0=h%3,r1=h/3%3,c0=h/9%3,c1=h/27%3;for(int a=0;a<3;a++){int b=(r0-a+3)%3,c=(c0-a+3)%3,d=(r1-c+3)%3;if((b+d)%3==c1)pairMin[h]=min(pairMin[h],a+b+c+d);}}
 for(int &x:R)cin>>x;for(int &x:g)cin>>x;int cv,K[8];A a;long long total=0,totalpairs=0,totaljoin=0,actual=0;while(cin>>a.id>>a.n>>a.M>>cv){for(int &x:K)cin>>x;a.xs.resize(a.n);for(int &x:a.xs)cin>>x;if(a.n>40)continue;
 a.Q.clear();for(int x=0;x<1024;x++){bool ok=true;for(int u:K)if(__builtin_parity(x&(u&1023))!=(u>>10)){ok=false;break;}if(ok)a.Q.push_back(x);}assert(a.Q.size()==128);
 uint8_t basearr[128];for(int j=0;j<128;j++)basearr[j]=R[a.Q[j]];Vec base=load(basearr);
 vector<int>H;for(int x:a.Q)H.push_back(x^a.Q[0]);sort(H.begin(),H.end());U masks[1024]={};for(int v:H)for(int i=0;i<a.n;i++)if(!__builtin_parity(v&a.xs[i]))masks[v]|=1ULL<<i;
 int va=0,vb=0,aa=0,bb=0;U best=~0ULL,second=~0ULL;for(int x:H)if(x)for(int y:H)if(x<y&&y<(x^y)){U z=(1ULL<<__builtin_popcountll(masks[x]))+(1ULL<<__builtin_popcountll(masks[y]))+(1ULL<<__builtin_popcountll(masks[x^y]));if(z<best){second=best;aa=va;bb=vb;best=z;va=x;vb=y;}else if(z<second){second=z;aa=x;bb=y;}}assert(aa&&bb);va=aa;vb=bb;
 long long trials=0,pc=0,jc=0,ac=0;
 try{
 auto vaa=project(a,va,masks[va],trials);auto vbb=project(a,vb,masks[vb],trials);auto vcc=project(a,va^vb,masks[va^vb],trials);U common=masks[va]&masks[vb];
 auto A=records(a,vaa,0,va);auto B=records(a,vbb,common,vb);auto C=records(a,vcc,common,va^vb);
 unordered_map<U,vector<int>>bm,cm;for(int i=0;i<(int)B.size();i++)bm[B[i].bits&common].push_back(i);for(int i=0;i<(int)C.size();i++)cm[C[i].bits&common].push_back(i);
 int mapA[1024],mapB[1024];int ii=0;for(int x:a.Q)if(x<(x^va))mapA[x]=mapA[x^va]=ii++;ii=0;for(int x:a.Q)if(x<(x^vb))mapB[x]=mapB[x^vb]=ii++;
 vector<array<int,4>>sq;for(int x:a.Q)if(x<min({x^va,x^vb,x^va^vb}))sq.push_back({mapA[x],mapA[x^vb],mapB[x],mapB[x^va]});assert(sq.size()==32);
 for(auto&x:A){U k=x.bits&common;if(cm[k].empty())continue;for(int j:bm[k]){pc++;auto&y=B[j];int lb=0;for(auto p:sq){int t=x.proj[p[0]]+3*x.proj[p[1]]+9*y.proj[p[2]]+27*y.proj[p[3]];lb+=pairMin[t];if(lb>a.M)break;}if(lb>a.M)continue;
 Vec ab=add(add(base,x.delta),y.delta);
 for(int l:cm[k]){jc++;auto&z=C[l];U sub=x.bits|y.bits|z.bits;if(!sub)continue;Vec res=add(ab,z.delta);if(mass(res)>a.M)continue;ac++;
 cout<<a.id<<" "<<sub<<endl;
 }}}
 cerr<<"id "<<a.id<<" modes "<<a.n<<" mass "<<a.M<<" proj "<<trials<<" pairs "<<pc<<" joins "<<jc<<" actual "<<ac<<endl;total+=trials;totalpairs+=pc;totaljoin+=jc;actual+=ac;
 }catch(exception&e){cerr<<"CAP id "<<a.id<<endl;}
 }
 cerr<<"TOTAL projection trials "<<total<<" pairs "<<totalpairs<<" joins "<<totaljoin<<" actual "<<actual<<endl;
}
