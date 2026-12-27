#include<bits/stdc++.h>
using namespace std;using U=uint16_t;struct State{array<U,21> cover{};array<short,21> remain{};};
int rot(int v){int r=0;for(int j=0;j<3;j++)r|=(int[]){0,2,3,1}[v>>(2*j)&3]<<(2*j);return r;}
inline int pop(U v){return __builtin_popcount((unsigned)v);}
int id[64],P[21],n[21],chosen[21],f,da,db;vector<int>occup;vector<U>tags[21],loc[21];vector<int>target[21][21];vector<vector<U>>pairs[21][21];long long nodes;bool found;
U dif(U a,U b){U v=0;for(unsigned x=a;x;x&=x-1)for(unsigned y=b;y;y&=y-1)v|=1<<(__builtin_ctz(x)^__builtin_ctz(y));return v;}
bool project(const State &s,State &t,int i,int a){t=s;t.cover[i]|=loc[i][a];t.remain[i]-=8*n[i]+n[i]*(n[i]-1)/2+1;if(pop(t.cover[i])+t.remain[i]<16)return false;
 for(int j:occup)if(chosen[j]>=0)for(int k:target[i][j]){t.cover[k]|=pairs[i][j][a][chosen[j]];t.remain[k]-=n[i]*n[j];if(pop(t.cover[k])+t.remain[k]<16)return false;}
 return true;}
void rec(const State&s,vector<unsigned> domain,int depth){
 nodes++;if(depth==(int)occup.size()){for(U v:s.cover)if(v!=65535)return;found=true;return;}
 int best=-1,minc=17;for(int i:occup)if(chosen[i]<0){unsigned d=0;for(unsigned z=domain[i];z;z&=z-1){int a=__builtin_ctz(z);State t;if(project(s,t,i,a))d|=1u<<a;}domain[i]=d;int k=__builtin_popcount(d);if(!k)return;if(k<=minc){best=i;minc=k;}}
 for(unsigned z=domain[best];z&&!found;){int a=31-__builtin_clz(z);z^=1u<<a;State t;assert(project(s,t,best,a));chosen[best]=a;rec(t,domain,depth+1);chosen[best]=-1;}
}
int main(){int num=0;for(int v=1;v<64;v++){int a=rot(v),b=rot(a);if(v==min({v,a,b})){id[v]=id[a]=id[b]=num;P[num++]=v;}}
 int ci=0;while(cin>>f>>da>>db){for(int &v:n)cin>>v;occup.clear();State init;int z=0;
 for(int i=0;i<21;i++)if(n[i]){occup.push_back(i);tags[i].clear();loc[i].clear();set<U> v;U base=n[i]==1?1:(1u|(1u<<(z++?db:da)));
  for(int a=0;a<16;a++){U x=dif(base,1u<<a);if(v.insert(x).second){tags[i].push_back(x);loc[i].push_back(dif(x,f)|dif(x,x));}}
  init.remain[i]+=8*n[i]+n[i]*(n[i]-1)/2+1;
 }
 assert(z==2);
 for(int i:occup)for(int j:occup)if(i!=j){target[i][j].clear();set<int> tt;for(int a=P[i],k=0;k<3;k++,a=rot(a))for(int b=P[j],l=0;l<3;l++,b=rot(b))tt.insert(id[a^b]);assert(tt.size()==3);for(int t:tt){target[i][j].push_back(t);if(i<j)init.remain[t]+=n[i]*n[j];}
 pairs[i][j].assign(tags[i].size(),vector<U>(tags[j].size()));for(int a=0;a<(int)tags[i].size();a++)for(int b=0;b<(int)tags[j].size();b++)pairs[i][j][a][b]=dif(tags[i][a],tags[j][b]);
 }
 fill(chosen,chosen+21,-1);vector<unsigned> dom(21);for(int i:occup)dom[i]=(1u<<tags[i].size())-1;nodes=0;found=false;rec(init,dom,0);assert(!found);cout<<ci++<<" NO "<<nodes<<endl;
 }cout<<"PASS "<<ci<<" cases"<<endl;}
