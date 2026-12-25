#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;U bit(int i){return U(1)<<i;}int first(U x){auto l=(uint64_t)x;return l?__builtin_ctzll(l):64+__builtin_ctzll((uint64_t)(x>>64));}int pop(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
pair<bool,vector<U>> filter(vector<U>const&back,int N,bool fast){
 int K=back.size();vector<pair<int,int>>order;for(int j=0;j<K;j++)order.emplace_back(pop(back[j]),j);sort(order.begin(),order.end());int matched[128];fill(matched,matched+N,-1);U occupied=0;
 auto aug=[&](auto&&self,int j,U&seen)->bool{U q=back[j]&~seen;if(fast){U fr=q&~occupied;if(fr){int v=first(fr);matched[v]=j;occupied|=bit(v);return true;}}while(q){int v=first(q);q&=q-1;if(seen&bit(v))continue;seen|=bit(v);if(matched[v]<0||self(self,matched[v],seen)){matched[v]=j;occupied|=bit(v);return true;}}return false;};
 for(auto [num,j]:order){U seen=0;if(!aug(aug,j,seen))return {false,{}};}
 U revAdj[128]={},free=0,assigned=0;for(int r=0;r<N;r++)if(matched[r]<0)free|=bit(r);else{assigned|=bit(r);U q=back[matched[r]];while(q){int v=first(q);q&=q-1;revAdj[v]|=bit(r);}}
 auto reach=[&](U seed){U front=seed,seen=front;while(front){U nx=0;while(front){int v=first(front);front&=front-1;nx|=revAdj[v];}front=nx&~seen;seen|=front;}return seen;};
 U toFree=reach(free);vector<U>result(K);if(!fast){for(int r=0;r<N;r++)if(matched[r]>=0)result[matched[r]]=back[matched[r]]&(toFree|reach(bit(r)));return {true,result};}
 U residual=assigned&~toFree,on=0,cmask[128]={};int comp[128],idx[128],low[128],stack[128],top=0,clock=0,nc=0;fill(comp,comp+N,-1);fill(idx,idx+N,-1);
 auto tarjan=[&](auto&&self,int u)->void{idx[u]=low[u]=clock++;stack[top++]=u;on|=bit(u);U q=revAdj[u]&residual;while(q){int v=first(q);q&=q-1;if(idx[v]<0){self(self,v);low[u]=min(low[u],low[v]);}else if(on&bit(v))low[u]=min(low[u],idx[v]);}if(low[u]==idx[u]){int v;do{v=stack[--top];on&=~bit(v);comp[v]=nc;cmask[nc]|=bit(v);}while(v!=u);nc++;}};
 U q=residual;while(q){int u=first(q);q&=q-1;if(idx[u]<0)tarjan(tarjan,u);}
 for(int r=0;r<N;r++)if(matched[r]>=0)result[matched[r]]=back[matched[r]]&(toFree|(comp[r]<0?U(0):cmask[comp[r]]));
 return {true,result};
}
int main(){mt19937 rng(417);int pos=0,forced=0;for(int k=0;k<20000;k++){int N=2+rng()%127,K=1+rng()%min(N,51);int density=1+rng()%90;vector<U>d(K);for(auto&z:d)for(int v=0;v<N;v++)if((int)(rng()%100)<density)z|=bit(v);auto a=filter(d,N,false),b=filter(d,N,true);assert(a==b);pos+=a.first;if(k<2000&&a.first){for(int j=0;j<K;j++){U q=d[j];while(q){int v=first(q);q&=q-1;auto c=d;c[j]=bit(v);bool ok=filter(c,N,false).first;assert(ok==bool(a.second[j]&bit(v)));forced++;}}}}
 cout<<"matching controls 20000 random domains, feasible "<<pos<<", explicit forced-edge checks "<<forced<<"; all identical\n";
}
