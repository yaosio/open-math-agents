#include<bits/stdc++.h>
using namespace std;using V=vector<pair<int,int>>;struct St{array<array<int,4>,21>count{};array<int,21>remain{};};int P[21],idx[64],p[21],asg[21];vector<int>act,root;vector<vector<int>>cand[21];vector<V>local[21];vector<V> pairc[21][21];long long nodes;bool found;
int rot(int x){int y=0;for(int i=0;i<3;i++)y|=(int[]){0,2,3,1}[x>>(2*i)&3]<<(2*i);return y;}
V contrib(const vector<int>&a,const vector<int>&b,bool same=false){V r;map<int,int>c;for(int i=0;i<(int)a.size();i++)for(int j=0;j<(int)b.size();j++){if(same&&i>=j)continue;int q=a[i]^b[j],w=q>>2;if(w&&P[idx[w]]==w)c[4*idx[w]+(q&3)]++;}for(auto[x,y]:c)r.emplace_back(x,y);return r;}
bool add(St &s,const V&v){for(auto [i,x]:v){int l=i/4,d=i%4;s.count[l][d]+=x;s.remain[l]-=x;int cap=s.remain[l];for(int z:s.count[l])cap+=min(4,z);if(cap<16)return false;}return true;}
bool put(const St&s,St&t,int i,int k){t=s;if(!add(t,local[i][k]))return false;for(int j:act)if(asg[j]>=0&&!add(t,pairc[i][j][k*cand[j].size()+asg[j]]))return false;return true;}
void rec(const St&s,vector<unsigned> dom,int depth){nodes++;if(depth==(int)act.size()){found=true;return;}int best=-1,mn=100;for(int i:act)if(asg[i]<0){unsigned d=0;for(unsigned z=dom[i];z;z&=z-1){int k=__builtin_ctz(z);St t;if(put(s,t,i,k))d|=1u<<k;}dom[i]=d;int k=__builtin_popcount(d);if(!k)return;if(k<=mn)mn=k,best=i;}
 for(unsigned z=dom[best];z&&!found;){int k=31-__builtin_clz(z);z^=1u<<k;St t;assert(put(s,t,best,k));asg[best]=k;rec(t,dom,depth+1);asg[best]=-1;}}
int main(){int n=0;for(int x=1;x<64;x++){int a=rot(x),b=rot(a);if(x==min({x,a,b})){P[n]=x;idx[x]=idx[a]=idx[b]=n++;}}
 string tag;cin>>tag;for(int&i:p)cin>>i;for(int i=0;i<4;i++)for(int j=0;j<(int[]){4,1,3,0}[i];j++)root.push_back(i);
 St s;
 for(int i=0;i<21;i++)if(p[i]){act.push_back(i);for(int a=0;a<4;a++)for(int b=a;b<4;b++){if(p[i]==1&&a!=b)continue;vector<int>x;int w=P[i];for(int k=0;k<3;k++){x.push_back(a|(w<<2));if(p[i]==2)x.push_back(b|(w<<2));w=rot(w);}cand[i].push_back(x);}
  for(auto&x:cand[i]){V v=contrib(x,root),z=contrib(x,x,true);v.insert(v.end(),z.begin(),z.end());local[i].push_back(v);}
  for(auto [j,v]:local[i][0])s.remain[j/4]+=v;
 }
 for(int i:act)for(int j:act)if(i<j){for(auto&a:cand[i])for(auto&b:cand[j])pairc[i][j].push_back(contrib(a,b));for(auto&b:cand[j])for(auto&a:cand[i])pairc[j][i].push_back(contrib(b,a));for(auto [k,v]:pairc[i][j][0])s.remain[k/4]+=v;}
 fill(asg,asg+21,-1);vector<unsigned>dom(21);for(int i:act)dom[i]=(1u<<cand[i].size())-1;rec(s,dom,0);assert(!found);cout<<"PASS independent explicit projected pair enumeration "<<nodes<<" nodes, zero full covers"<<endl;
}
