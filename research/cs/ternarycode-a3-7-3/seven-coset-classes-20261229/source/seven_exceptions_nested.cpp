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
vector<U>catalogue(const vector<int>&V,size_t c,int k=12){
 for(int i=0;i<63;i++){G[i]=0;for(int j=0;j<63;j++)if(D[V[i]][V[j]]>=3)G[i]|=1ull<<j;}
 catalog.clear();catcap=c;en((1ull<<63)-1,k,0);return catalog;
}
vector<U>reps(const vector<int>&V,const Proj&p,const vector<U>&cat){
 int ix[243];fill(ix,ix+243,-1);for(int i=0;i<63;i++)ix[V[i]]=i;U map[9][63];assert(p.K.size()==9);
 for(int k=0;k<9;k++)for(int i=0;i<63;i++){int j=ix[plus5(V[i],p.K[k])];assert(j>=0);map[k][i]=1ull<<j;}
 unordered_set<U>seen;vector<U>R;for(U a:cat){if(seen.count(a))continue;R.push_back(a);for(int k=0;k<9;k++){U z=0;for(U q=a;q;q&=q-1)z|=map[k][low(q)];seen.insert(z);}}assert(seen.size()==cat.size());return R;
}
int extend(const Proj&p,unsigned mask,int inner,const vector<int>&V,const vector<U>&R,uint64_t &tot,uint64_t &uniq,int need=22){
 auto B=pool(p,mask,inner,1),C=pool(p,mask,inner,2);vector<int>W0=B;W0.insert(W0.end(),C.begin(),C.end());assert(W0.size()==126);
 W good[63];for(int i=0;i<63;i++){good[i]=0;for(int j=0;j<126;j++)if(D[V[i]][W0[j]]>=2)good[i]|=W(1)<<j;}
 for(int i=0;i<126;i++){A2[i]=0;for(int j=0;j<126;j++)if(D[W0[i]][W0[j]]+(i/63!=j/63)>=3)A2[i]|=W(1)<<j;}
 unordered_set<W,Hash>seen;for(U a:R){W q=(W(1)<<126)-1;for(U z=a;z;z&=z-1)q&=good[low(z)];if(!seen.insert(q).second)continue;uniq++;nodes=0;capped=false;if(dfs(q,need)){tot+=nodes;return 10;}tot+=nodes;if(capped)return 0;}
 return 20;
}
int main(int argc,char**argv){for(int i=0;i<243;i++){int z=i;for(int k=4;k>=0;k--)F[i][k]=z%3,z/=3;}int nP=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){if(!a&&!b&&!c)continue;int f=a?a:b?b:c;if(f!=1)continue;P[nP][0]=a;P[nP][1]=b;P[nP++][2]=c;}assert(nP==13);for(int a=0;a<243;a++)for(int b=0;b<243;b++)for(int k=0;k<5;k++)D[a][b]+=F[a][k]!=F[b][k];
 capnodes=1000000;ifstream in(argv[1]);int id;unsigned mask;string row;auto start=chrono::steady_clock::now();vector<pair<int,int>>pairs;for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)pairs.push_back({a,b});
 while(in>>id>>mask){for(int i=0;i<3;i++){in>>row;for(int j=0;j<7;j++)H[j][i]=row[j]-'0';}
 size_t best=200000;int choice=-1;vector<U>C12,C13;vector<int>V0;Proj bp;
 for(int j=0;j<21;j++){auto[a,b]=pairs[j];auto p=proj(a,b);auto V=pool(p,mask,b,0);auto x=catalogue(V,best-1,12);if(x.size()>=best)continue;auto y=catalogue(V,best-x.size()-1,13);if(x.size()+y.size()<best){best=x.size()+y.size();choice=j;C12=move(x);C13=move(y);V0=move(V);bp=move(p);}}
 if(choice<0){cout<<id<<" "<<mask<<" catalog cap"<<endl;continue;}
 auto R12=reps(V0,bp,C12),R13=reps(V0,bp,C13);
 cout<<id<<" "<<mask<<" projection "<<choice<<" 12 "<<C12.size()<<" reps "<<R12.size()<<" 13 "<<C13.size()<<" reps "<<R13.size()<<endl;
 bool closed=false;for(int inner:{bp.a,bp.b}){uint64_t n=0,uniq=0;int r13=extend(bp,mask,inner,V0,R13,n,uniq,21);int r12=(r13==20?extend(bp,mask,inner,V0,R12,n,uniq,22):r13);cout<<" inner "<<inner<<" rc13 "<<r13<<" rc12 "<<r12<<" nodes "<<n<<endl;if(r13==20&&r12==20){closed=true;break;}}
 cout<<"family "<<id<<" "<<mask<<" excluded "<<closed<<endl;
 }
 cerr<<"elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
