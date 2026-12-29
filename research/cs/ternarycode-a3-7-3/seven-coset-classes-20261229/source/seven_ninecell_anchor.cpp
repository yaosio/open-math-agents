// General 6-coset nested certificate search. Choose the smallest catalog of
// 12-codes among certified capped projections; quotient translations; cache
// equal two-color candidate pools. All computations exact (cap => unknown).
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using W=__uint128_t;int F[243][5],P[13][3],H[7][3],D[243][243];U G[63];W A2[126];uint64_t nodes,capnodes;bool capped;
int pc(W q){return __builtin_popcountll(U(q))+__builtin_popcountll(U(q>>64));}int low(W q){U a=q;return a?__builtin_ctzll(a):64+__builtin_ctzll(U(q>>64));}
int plus5(int a,int b){int z=0;for(int k=0;k<5;k++)z=z*3+(F[a][k]+F[b][k])%3;return z;}
vector<U>catalog;size_t catcap;
void en(U p,int need,U chosen){if(catalog.size()>catcap)return;if(!need){catalog.push_back(chosen);return;}if(__builtin_popcountll(p)<need)return;
 int V[63],C[63],n=0,c=0;U q=p;while(q){c++;U r=q;while(r){int i=__builtin_ctzll(r);U b=1ull<<i;r&=~b;q&=~b;r&=~G[i];V[n]=i;C[n++]=c;}}
 for(int j=n-1;j>=0;j--){if(C[j]<need)return;int i=V[j];U b=1ull<<i;en(p&G[i],need-1,chosen|b);if(catalog.size()>catcap)return;p&=~b;}
}
bool dfs(W p,int need){nodes++;if(nodes>capnodes){capped=true;return false;}if(!need)return true;if(pc(p)<need)return false;int V[126],C[126],n=0,c=0;W q=p;
 while(q){c++;W r=q;while(r){int i=low(r);W b=W(1)<<i;r&=~b;q&=~b;r&=~A2[i];V[n]=i;C[n++]=c;}}
 for(int j=n-1;j>=0;j--){if(C[j]<need)return false;int i=V[j];W b=W(1)<<i;if(dfs(p&A2[i],need-1))return true;if(capped)return false;p&=~b;}return false;
}
struct Hash{size_t operator()(W a)const{return hash<U>{}(U(a))^(hash<U>{}(U(a>>64))<<1);}};
struct Proj{array<int,5>ret;int a,b;vector<int>sy[27];vector<int>K;};
Proj proj(int a,int b){
 Proj p;p.a=a;p.b=b;int z=0;for(int j=0;j<7;j++)if(j!=a&&j!=b)p.ret[z++]=j;for(int i=0;i<243;i++){int x[3]={};for(int k=0;k<5;k++)for(int j=0;j<3;j++)x[j]+=F[i][k]*H[p.ret[k]][j];int d=9*(x[0]%3)+3*(x[1]%3)+x[2]%3;p.sy[d].push_back(i);if(!d)p.K.push_back(i);}for(auto&v:p.sy)assert(v.size()==9);return p;
}
vector<int>pool(const Proj&p,unsigned mask,int inner,int value){
 vector<int>V;for(int j=0;j<27;j++)if(mask>>j&1){int a=j/9,b=j/3%3,c=j%3;int d=9*((a-value*H[inner][0]+6)%3)+3*((b-value*H[inner][1]+6)%3)+(c-value*H[inner][2]+6)%3;V.insert(V.end(),p.sy[d].begin(),p.sy[d].end());}assert(V.size()==63);sort(V.begin(),V.end());return V;
}
vector<U>catalogue(const vector<int>&V,size_t c){
 for(int i=0;i<63;i++){G[i]=0;for(int j=0;j<63;j++)if(D[V[i]][V[j]]>=3)G[i]|=1ull<<j;}
 catalog.clear();catcap=c;en((1ull<<63)-1,12,0);return catalog;
}
vector<U>reps(const vector<int>&V,const Proj&p,const vector<U>&cat){
 int ix[243];fill(ix,ix+243,-1);for(int i=0;i<63;i++)ix[V[i]]=i;U map[9][63];assert(p.K.size()==9);
 for(int k=0;k<9;k++)for(int i=0;i<63;i++){int j=ix[plus5(V[i],p.K[k])];assert(j>=0);map[k][i]=1ull<<j;}
 unordered_set<U>seen;vector<U>R;for(U a:cat){if(seen.count(a))continue;R.push_back(a);for(int k=0;k<9;k++){U z=0;for(U q=a;q;q&=q-1)z|=map[k][low(q)];seen.insert(z);}}assert(seen.size()==cat.size());return R;
}
int extend(const Proj&p,unsigned mask,int inner,const vector<int>&V,const vector<U>&R,uint64_t &tot,uint64_t &uniq){
 auto B=pool(p,mask,inner,1),C=pool(p,mask,inner,2);vector<int>W0=B;W0.insert(W0.end(),C.begin(),C.end());assert(W0.size()==126);
 W good[63];for(int i=0;i<63;i++){good[i]=0;for(int j=0;j<126;j++)if(D[V[i]][W0[j]]>=2)good[i]|=W(1)<<j;}
 for(int i=0;i<126;i++){A2[i]=0;for(int j=0;j<126;j++)if(D[W0[i]][W0[j]]+(i/63!=j/63)>=3)A2[i]|=W(1)<<j;}
 unordered_set<W,Hash>seen;for(U a:R){W q=(W(1)<<126)-1;for(U z=a;z;z&=z-1)q&=good[low(z)];if(!seen.insert(q).second)continue;uniq++;nodes=0;capped=false;if(dfs(q,22)){tot+=nodes;return 10;}tot+=nodes;if(capped)return 0;}
 return 20;
}

// 9 cell occupancy cap for fixed 12-word anchor. All remaining cells
// filtered by cross distances. Exact independent clique maxima; sum.
int maxcell(vector<int> &V, U q){
 for(int i=0;i<63;i++){A2[i]=0;for(int j=0;j<63;j++)if(D[V[i]][V[j]]>=3)A2[i]|=W(1)<<j;}
 for(int k=12;k>=1;k--){nodes=0;capped=false;if(dfs(q,k))return k;assert(!capped);}
 return 0;
}
vector<int> cell(const Proj&p,unsigned mask,int x,int y){
 vector<int> V;for(int j=0;j<27;j++)if(mask>>j&1){int a=j/9,b=j/3%3,c=j%3;
 int d=9*((a-x*H[p.a][0]-y*H[p.b][0]+12)%3)+3*((b-x*H[p.a][1]-y*H[p.b][1]+12)%3)+(c-x*H[p.a][2]-y*H[p.b][2]+12)%3;V.insert(V.end(),p.sy[d].begin(),p.sy[d].end());}sort(V.begin(),V.end());assert(V.size()==63);return V;
}
bool feasible(int C[9], int i,int rem){
 if(i==9)return rem==0;
 if(rem<0)return false;int rest=0;for(int j=i;j<9;j++)rest+=C[j];if(rest<rem)return false;
 return true;
}
int main(int argc,char**argv){
 for(int i=0;i<243;i++){int z=i;for(int k=4;k>=0;k--)F[i][k]=z%3,z/=3;}
 int nP=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){if(!a&&!b&&!c)continue;int f=a?a:b?b:c;if(f!=1)continue;P[nP][0]=a;P[nP][1]=b;P[nP++][2]=c;}assert(nP==13);for(int a=0;a<243;a++)for(int b=0;b<243;b++)for(int k=0;k<5;k++)D[a][b]+=F[a][k]!=F[b][k];
 capnodes=100000000;ifstream in(argv[1]);int h,nc;unsigned mask;int cols[7];vector<pair<int,int>>pairs;for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)pairs.push_back({a,b});
 while(in>>h>>mask){for(int&i:cols)in>>i;in>>nc;vector<int>js(nc);for(int&j:js)in>>j;for(int i=0;i<7;i++)for(int k=0;k<3;k++)H[i][k]=P[cols[i]][k];
 for(int j:js){auto[a,b]=pairs[j];auto p=proj(a,b);vector<int> V[9];for(int x=0;x<3;x++)for(int y=0;y<3;y++)V[3*x+y]=cell(p,mask,x,y);
 auto cat=catalogue(V[0],1000000);assert(cat.size()<=1000000);auto R=reps(V[0],p,cat);int surv=0,best=0;map<int,int> hist;
 U good[9][63];for(int c=1;c<9;c++)for(int i=0;i<63;i++){good[c][i]=0;for(int k=0;k<63;k++)if(D[V[0][i]][V[c][k]]+(c/3!=0)+(c%3!=0)>=3)good[c][i]|=U(1)<<k;}
 map<pair<int,U>,int> memo;
 for(U r:R){int caps[9]={12};U Q[9]={r};int total=12;for(int c=1;c<9;c++){U q=(U(1)<<63)-1;for(U z=r;z;z&=z-1)q&=good[c][low(z)];Q[c]=q;auto k=make_pair(c,q);auto it=memo.find(k);int z=it==memo.end()?memo[k]=maxcell(V[c],q):it->second;caps[c]=z;total+=z;}hist[total]++;best=max(best,total);if(total>=100){surv++;cout<<"anchor "<<h<<" "<<mask<<" "<<a<<" "<<b<<" "<<r;for(int c=0;c<9;c++)cout<<" "<<caps[c];for(int c=1;c<9;c++)cout<<" "<<Q[c];cout<<endl;}}
 cerr<<h<<" "<<mask<<" pair "<<a<<" "<<b<<" cat "<<cat.size()<<" reps "<<R.size()<<" survivors "<<surv<<" max "<<best<<" hist";for(auto[k,v]:hist)cerr<<" "<<k<<":"<<v;cerr<<endl;
 }
 }
}
