#include<bits/stdc++.h>
using namespace std;using U=uint32_t;using V=vector<int>;
int r,N,G[5],cap[32],cnt[32];vector<V> types;long long nodes,systems;
void add(U M,set<V>&all){int n=__builtin_popcount(M);if(n<2||n>17)return;
 V c(N+1);c[N]=n;for(int x=0;x<N;x++)if(M>>x&1){int w=0;for(int i=0;i<5;i++)if(M>>(x^G[i])&1)w+=i==4?2:1;if(w%3!=2)return;for(int y=x+1;y<N;y++)if(M>>y&1){int d=x^y;if(++c[d]>cap[d])return;}}
 all.insert(c);
}
bool rec(int left,int hi,int odd){nodes++;if(left==0){if(odd!=1)return false;for(int i=1;i<N;i++)if(cap[i]==2?(cnt[i]!=0&&cnt[i]!=2):(cnt[i]!=cap[i]))return false;return true;}
 for(int i=hi;i>=0;i--){auto &a=types[i];int n=a[N];if(n>left||odd+(n&1)>1)continue;bool ok=true;for(int d=1;d<N;d++)if(cnt[d]+a[d]>cap[d])ok=false;if(!ok)continue;
 for(int d=1;d<N;d++)cnt[d]+=a[d];if(rec(left-n,i,odd+(n&1)))return true;for(int d=1;d<N;d++)cnt[d]-=a[d];
 }return false;
}
void check(V K){
 // independent quotient: identify cosets explicitly then choose quotient basis.
 int id[32];fill(id,id+32,-1);for(int v:K)id[v]=0;V span={0};for(int x=1;x<32;x++)if(id[x]<0){int n=span.size();for(int i=0;i<n;i++){for(int z:K)id[span[i]^x^z]=i+n;span.push_back(span[i]^x);}}
 N=span.size();assert(N==8||N==16||N==32);r=__builtin_ctz(N);for(int i=0;i<5;i++)G[i]=id[1<<i];fill(cap,cap+32,2);for(int i=0;i<5;i++)cap[G[i]]=(i==4?4:3);
 set<V>all;if(N<32){for(U m=1;m<(1u<<N);m++)add(m,all);}
 else { // enumerate layer sets and partner completions via required/forbidden masks
 assert(G[4]==16);vector<int> req(1<<16,-1);for(U m=0;m<1u<<16;m++){int p=0;bool ok=true;for(int x=0;x<16;x++)if(m>>x&1){int n=0;for(int i=0;i<4;i++)n+=m>>(x^G[i])&1;if(n==0||n==3)p|=1u<<x;else if(n!=2){ok=false;break;}}if(ok)req[m]=p;}
 for(U a=0;a<1u<<16;a++)if(req[a]>=0){U R=req[a],free=(~a)&65535u;for(U s=free;;s=(s-1)&free){U b=s|R;if(req[b]==(int)R)add(a|(b<<16),all);if(!s)break;}}
 }
 types.assign(all.rbegin(),all.rend());fill(cnt,cnt+32,0);assert(!rec(17,types.size()-1,0));systems++;
}
int main(){check({0});for(int a=1;a<32;a++)if(__builtin_popcount(a)>=3)check({0,a});set<V>ks;for(int a=1;a<32;a++)for(int b=a+1;b<32;b++){V v={0,a,b,a^b};sort(v.begin(),v.end());if(all_of(v.begin()+1,v.end(),[](int x){return __builtin_popcount(x)>=3;}))ks.insert(v);}for(auto&v:ks)check(v);cout<<"PASS "<<systems<<" relation-code systems "<<nodes<<" exact combination nodes, no 17-point group"<<endl;}
