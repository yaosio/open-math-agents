#include<bits/stdc++.h>
using namespace std;using U=uint32_t;using V=vector<int>;int g[5],r,lim[32],N;long long tuples,types,combos;set<V> signatures;int target[5]={3,3,3,3,4};
struct T{U m;V cnt;int n;};vector<T>ts;int cnt[32],chosen[9];
U canon(U m){U best=m;for(int s=1;s<N;s++){U z=0;for(U a=m;a;a&=a-1)z|=1u<<(__builtin_ctz(a)^s);best=min(best,z);}return best;}
void add(U m){int n=__builtin_popcount(m);if(n<2||n>17)return;
 for(U a=m;a;a&=a-1){int x=__builtin_ctz(a),v=0;for(int i=0;i<5;i++)if(m>>(x^g[i])&1)v+=(i==4?2:1);if(v%3!=2)return;}
 V c(N);for(U a=m;a;a&=a-1){int x=__builtin_ctz(a);for(U b=a&(a-1);b;b&=b-1){int y=__builtin_ctz(b),d=x^y;if(++c[d]>lim[d])return;}}
 if(canon(m)!=m)return;ts.push_back({m,c,n});
}
void rec(int left,int lo,int odd,int k){if(odd>1)return;if(!left){if(odd!=1)return;for(int i=0;i<5;i++)if(cnt[g[i]]!=target[i])return;for(int d=1;d<N;d++)if(lim[d]==2&&cnt[d]==1)return;combos++;V ns;for(int i=0;i<k;i++)ns.push_back(ts[chosen[i]].n);signatures.insert(ns);return;}
 for(int i=lo;i<(int)ts.size();i++){auto&t=ts[i];if(t.n>left)break;bool ok=1;for(int d=1;d<N;d++)if(cnt[d]+t.cnt[d]>lim[d]){ok=0;break;}if(!ok)continue;for(int d=1;d<N;d++)cnt[d]+=t.cnt[d];chosen[k]=i;rec(left-t.n,i,odd+(t.n&1),k+1);for(int d=1;d<N;d++)cnt[d]-=t.cnt[d];}
}
void check(){N=1<<r;fill(lim,lim+32,2);for(int i=0;i<5;i++)lim[g[i]]=target[i];ts.clear();
 if(r<5){for(U m=1;m<(1u<<N);m++)add(m);}
 else{ // independent directions, ordered normalization makes g[i]=2^i
  assert(g[4]==16);map<U,vector<U>>groups;
  for(U m=0;m<(1u<<16);m++){if(__builtin_popcount(m)>17)continue;U req=0;bool ok=true;for(U a=m;a;a&=a-1){int x=__builtin_ctz(a),d=0;for(int i=0;i<4;i++)d+=m>>(x^g[i])&1;if(d==0||d==3)req|=1u<<x;else if(d!=2){ok=false;break;}}if(ok)groups[req].push_back(m);}
  for(auto &[h,L]:groups)for(U a:L)for(U b:L)if((a&b)==h)add(a|(b<<16));
 }
 sort(ts.begin(),ts.end(),[](const T&a,const T&b){return a.n<b.n;});
 // Duplicate count vectors interchangeable for within-span proof.
 set<V>seen;ts.erase(remove_if(ts.begin(),ts.end(),[&](const T&t){return !seen.insert(t.cnt).second;}),ts.end());
 types+=ts.size();long long before=combos;signatures.clear();fill(cnt,cnt+32,0);rec(17,0,0,0);cout<<"type "<<r;for(int i:g)cout<<" "<<i;cout<<" fibers "<<ts.size()<<" combos "<<combos-before<<" sizes";for(auto&v:signatures){cout<<" [";for(int x:v)cout<<x<<",";cout<<"]";}cout<<endl;
}
void gen(int i,int rk){if(i==5){r=rk;tuples++;check();return;}for(int x=1;x<=(1<<rk);x++){if(find(g,g+i,x)!=g+i)continue;g[i]=x;gen(i+1,rk+(x==(1<<rk)));}}
int main(){gen(0,0);cerr<<"tuples "<<tuples<<" fiber types "<<types<<" combos "<<combos<<endl;}
