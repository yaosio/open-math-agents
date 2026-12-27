#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
U P[4],by[32],loc[64],need;vector<int>S;set<U>sol;long long nodes=0,limit=100000000;
int pc(U x){return __builtin_popcountll(x);}
U can(U x){U best=x;for(U t=x;t;t&=t-1){int a=__builtin_ctzll(t);U y=0;for(U z=x;z;z&=z-1)y|=1ULL<<(__builtin_ctzll(z)^a);best=min(best,y);}return best;}
U dif(U x){U D=1;for(U a=x;a;a&=a-1)for(U b=a&(a-1);b;b&=b-1)D|=1ULL<<(__builtin_ctzll(a)^__builtin_ctzll(b));return D;}
U sum(U x,U y){U z=0;for(U a=x;a;a&=a-1)for(U b=y;b;b&=b-1)z|=1ULL<<(__builtin_ctzll(a)^__builtin_ctzll(b));return z;}
void dfs(U cov,U allowed,U chosen,int left){nodes++;if(nodes>limit)return;
 if(!left){if(cov==0xffffffffULL)sol.insert(can(chosen));return;}
 for(int i=0;i<4;i++){int n=8-pc((cov>>(8*i))&255);if(n>left)return;if(n==left)for(int j=0;j<8;j++)if(cov>>(8*i+j)&1)allowed&=~by[8*i+j];}
 if(pc(allowed)<left)return;
 if(cov==0xffffffffULL){assert(left==1);for(U z=allowed;z;z&=z-1)sol.insert(can(chosen|(z&-z)));return;}
 U C=0;int best=999;for(int i=0;i<32;i++)if(!(cov>>i&1)){U m=by[i]&allowed;if(pc(m)<best){C=m;best=pc(m);if(best<=1)break;}}
 while(C){U b=C&-C;C^=b;allowed&=~b;int p=__builtin_ctzll(b);dfs(cov|loc[p],allowed,chosen|b,left-1);if(nodes>limit)return;}
}
int main(int argc,char**argv){limit=atoll(argv[1]);P[0]=255;P[1]=P[2]=0;for(int x=0;x<8;x++){P[1]|=1ULL<<(8*x);P[2]|=1ULL<<(9*x);}
 for(int id=0;id<2;id++){int a=2,b=4,c=id==0?3:5;P[3]=0;for(int x=0;x<8;x++){int y=(x&1?a:0)^(x&2?b:0)^(x&4?c:0);P[3]|=1ULL<<(x|(y<<3));}
 need=~(P[0]|P[1]|P[2]|P[3]);assert(pc(need)==35);fill(loc,loc+64,0);for(int i=0;i<4;i++){U used=0;int c0=0;for(int p=0;p<64;p++)if(!(used>>p&1)){U m=0;for(U z=P[i];z;z&=z-1)m|=1ULL<<(p^__builtin_ctzll(z));by[8*i+c0]=m;used|=m;for(U z=m;z;z&=z-1)loc[__builtin_ctzll(z)]|=1ULL<<(8*i+c0);c0++;}}
 nodes=0;sol.clear();dfs(loc[0],~1ULL,1,8);cerr<<"class "<<id<<" nodes "<<nodes<<" cap "<<(nodes>limit)<<" near9 "<<sol.size()<<endl;
 vector<pair<U,U>>V;for(U m:sol)V.push_back({m,dif(m)&need});long long passD=0,passOuter=0;
 for(int i=0;i<(int)V.size();i++)for(int j=0;j<=i;j++)if((V[i].second|V[j].second)==need){passD++;if(sum(V[i].first,V[j].first)==~0ULL){passOuter++;cout<<"CANDIDATE "<<id<<" ";for(U x: {V[i].first,V[j].first}){for(U z=x;z;z&=z-1)cout<<__builtin_ctzll(z)<<",";cout<<" ";}cout<<endl;}}
 cerr<<"class "<<id<<" internal "<<passD<<" outer "<<passOuter<<endl;
 }}
