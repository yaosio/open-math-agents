// Independent agreement CSP replay: exact cover of required cubic vertices,
// then direct 3-coloring of the square of the ordinary induced graph.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;constexpr U ALL=(1u<<21)-1;U A[21],N[21],N2[21],cube,low;int val[21],cnt[3],L,u;U ord,conf[21];long long calls=0,ccalls=0;map<array<U,3>,int> results;
bool local(){for(int i=0;i<21;i++)if(val[i]){int used=0;for(U b=A[i];b;b&=b-1){int j=__builtin_ctz(b);if(!val[j])continue;int r=7^(val[i]^val[j]);if(used&r)return false;used|=r;}}return true;}
bool color(U todo){ccalls++;if(!todo){bool ok=true;if(u<0){array<int,3> c{cnt[0],cnt[1],cnt[2]};sort(c.begin(),c.end());ok=c==array<int,3>{5,5,5}||c==array<int,3>{4,5,6};}else for(int i=0;i<3;i++){int z=L+cnt[i]+(i==0?0:1);if(z<11||z>12)ok=false;}
 if(ok){array<U,3>C{};int D=0;for(int c=0;c<3;c++){for(int i=0;i<21;i++)if(val[i]>>c&1)C[c]|=1u<<i;int k=__builtin_popcount(C[c]);D+=132-k*(23-k);}sort(C.begin(),C.end());assert(D>=0&&D<=2);if(!results.count(C)||D<results[C])results[C]=D;}return false;}
 int best=-1,dom=0,bs=4;for(U b=todo;b;b&=b-1){int i=__builtin_ctz(b),m=7;for(U w=conf[i]&~todo;w;w&=w-1)m&=~val[__builtin_ctz(w)];int k=__builtin_popcount(m);if(!k)return false;if(k<bs){best=i;dom=m;bs=k;}}
 for(int c=0;c<3;c++)if(dom>>c&1){int cap=u<0?6:12-L-(c!=0);if(cnt[c]>=cap)continue;val[best]=1<<c;cnt[c]++;if(local()&&color(todo^(1u<<best)))return true;cnt[c]--;val[best]=0;}return false;}
bool colorable(U T){ord=ALL^T;if(u>=0)ord^=1u<<u;fill(val,val+21,0);fill(cnt,cnt+3,0);for(U b=T;b;b&=b-1)val[__builtin_ctz(b)]=7;if(u>=0)val[u]=6;
for(U b=ord;b;b&=b-1){int i=__builtin_ctz(b);U nb=A[i]&ord;if(__builtin_popcount(nb)>2)return false;conf[i]=nb;for(U w=nb;w;w&=w-1)conf[i]|=A[__builtin_ctz(w)]&ord;conf[i]&=~(1u<<i);}
return local()&&color(ord);}
bool fillpack(U T,U avail,int need){if(!need)return colorable(T);if(__builtin_popcount(avail)<need)return false;while(avail){int i=__builtin_ctz(avail);U b=1u<<i;avail^=b;if(fillpack(T|b,avail&~N2[i],need-1))return true;if(__builtin_popcount(avail)<need)return false;}return false;}
bool cover(U T,U avail,U missing,int need){calls++;if(!missing)return fillpack(T,avail,need);if(!need||__builtin_popcount(avail)<need)return false;int best=-1,bc=5;U opts=0;for(U b=missing;b;b&=b-1){int j=__builtin_ctz(b);U p=avail&N[j];int k=__builtin_popcount(p);if(!k)return false;if(k<bc){best=j;opts=p;bc=k;}}
for(U b=opts;b;b&=b-1){int j=__builtin_ctz(b);if(cover(T|(1u<<j),avail&~N2[j],missing&~N[j],need-1))return true;}return false;}
int main(int argc,char**argv){ifstream f(argv[1]);ofstream s(argv[2]);string g,w;long long n=0,kept=0;auto start=chrono::steady_clock::now();while(f>>g){fill(A,A+21,0);int k=0;for(int j=1;j<21;j++)for(int i=0;i<j;i++,k++)if((g[1+k/6]-63)>>(5-k%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}cube=low=0;for(int i=0;i<21;i++){if(__builtin_popcount(A[i])==3)cube|=1u<<i;else low|=1u<<i;N[i]=A[i]|(1u<<i);N2[i]=N[i];for(U b=A[i];b;b&=b-1)N2[i]|=A[__builtin_ctz(b)];}
bool pass=false;u=-1;L=6;results.clear();cover(0,ALL,cube,L);
for(u=0;u<21;u++){U avail=ALL&~(1u<<u)&~(A[u]&cube),missing=cube&~N[u];for(L=6;L<=7;L++)cover(0,avail,missing,L);}
if(!results.empty()){kept++;s<<n<<" "<<results.size();for(auto[C,D]:results)s<<" "<<C[0]<<" "<<C[1]<<" "<<C[2]<<" "<<D;s<<"\n";}n++;if(n%100000==0)cerr<<n<<" kept "<<kept<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";}
cout<<"VERIFIED "<<n<<" graphs, kept "<<kept<<" cover calls "<<calls<<" color calls "<<ccalls<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";}
