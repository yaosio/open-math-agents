// Exact compatibility clique search for all surviving full-fiber removal masks, with
// global cap on new full triples and greedy color/remaining-tail upper bounds.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using W=__uint128_t;int F[2187][7],T[2187],P[2187],grp[99],K,target;U blockers[2187];vector<array<int,7>> old;vector<int> ids,chosen,answer;W adj[128],tail[81];int tcnt[81],n,fullUsed;uint64_t nodes;
int low(W x){U a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((U)(x>>64));}
int pop(W x){return __builtin_popcountll((U)x)+__builtin_popcountll((U)(x>>64));}
int hd(int a,int b){int d=0;for(int i=0;i<7;i++)d+=F[a][i]!=F[b][i];return d;}
int ubtail(W q){int s=0,extra=0;for(int t=0;t<81;t++){W p=q&tail[t];if(!p)continue;int n=pop(p),base=tcnt[t];s+=min(n,max(0,2-base));if(base+n>=3&&base<3)extra++;}return s+min(K-4-fullUsed,extra);}
void coloring(W q,vector<int>&v,vector<int>&c){int color=0;while(q){color++;W p=q;while(p){int i=low(p);W b=W(1)<<i;p&=~b;q&=~b;p&=~adj[i];v.push_back(i);c.push_back(color);}}}
int greedy_bound(W q){vector<W> colors;while(q){int i=low(q);q&=q-1;bool ok=false;for(W&c:colors)if(!(adj[i]&c)){c|=W(1)<<i;ok=true;break;}if(!ok)colors.push_back(W(1)<<i);}return colors.size();}
bool dfs(W q){
 nodes++;if((int)chosen.size()==target){answer=chosen;return true;}
 if(pop(q)+(int)chosen.size()<target||ubtail(q)+(int)chosen.size()<target||greedy_bound(q)+(int)chosen.size()<target)return false;
 // Independent branching: choose live vertex of maximum conflict degree; include/exclude.
 int k=-1,deg=-1;for(W z=q;z;z&=z-1){int i=low(z),d=pop(q&~adj[i]);if(d>deg){k=i;deg=d;}}
 if(k<0)return false;W b=W(1)<<k;int t=T[ids[k]];q&=~b;
 if(tcnt[t]<3&&!(tcnt[t]==2&&fullUsed==K-4)){tcnt[t]++;if(tcnt[t]==3)fullUsed++;chosen.push_back(k);W next=q&adj[k];
 if(tcnt[t]==3)next&=~tail[t];if(fullUsed==K-4)for(int j=0;j<81;j++)if(tcnt[j]>=2)next&=~tail[j];
 if(dfs(next))return true;chosen.pop_back();if(tcnt[t]==3)fullUsed--;tcnt[t]--;}
 return dfs(q);
}
bool solve(U q){ids.clear();chosen.clear();fullUsed=0;memset(tcnt,0,sizeof tcnt);memset(tail,0,sizeof tail);for(int i=0;i<2187;i++)if(!(blockers[i]&~q))ids.push_back(i);n=ids.size();if(n<target)return false;assert(n<128);memset(adj,0,sizeof adj);for(int i=0;i<n;i++){tail[T[ids[i]]]|=W(1)<<i;for(int j=0;j<n;j++)if(hd(ids[i],ids[j])>=3)adj[i]|=W(1)<<j;}return dfs((W(1)<<n)-1);}
int main(int argc,char**argv){K=atoi(argv[1]);target=3*K+1;ifstream in(argv[2]);string s;while(in>>s){array<int,7>a;for(int i=0;i<7;i++)a[i]=s[i]-'0';old.push_back(a);}assert(old.size()==99);
 map<int,int> G;for(auto w:old){int t=0;for(int j=3;j<7;j++)t=t*3+w[j];G[t]=0;}assert(G.size()==33);int u=0;for(auto&[a,b]:G)b=u++;
 for(int i=0;i<99;i++){int t=0;for(int j=3;j<7;j++)t=t*3+old[i][j];grp[i]=G[t];}
 for(int i=0;i<2187;i++){int t=i;for(int j=6;j>=0;j--)F[i][j]=t%3,t/=3;T[i]=i%81;P[i]=i/81;for(int j=0;j<99;j++){int d=0;for(int k=0;k<7;k++)d+=F[i][k]!=old[j][k];if(d<3)blockers[i]|=U(1)<<grp[j];}}
 ifstream masks(string(argv[2])+".k"+to_string(K)+".survive");U q;int ub,total=0;auto start=chrono::steady_clock::now();int maxpool=0;
 while(masks>>q>>ub){bool ok=solve(q);total++;maxpool=max(maxpool,n);if(ok){vector<array<int,7>>check;for(int i=0;i<99;i++)if(!(q>>grp[i]&1))check.push_back(old[i]);for(int i:answer){array<int,7>w;for(int j=0;j<7;j++)w[j]=F[ids[i]][j];check.push_back(w);}assert(check.size()==100);for(int i=0;i<100;i++)for(int j=0;j<i;j++){int d=0;for(int k=0;k<7;k++){assert(check[i][k]>=0&&check[i][k]<=2);d+=check[i][k]!=check[j][k];}assert(d>=3);}ofstream out("/tmp/a373-ANSWER.txt");for(int i=0;i<99;i++)if(!(q>>grp[i]&1)){for(int x:old[i])out<<x;out<<"\n";}for(int i:answer){for(int x:F[ids[i]])out<<x;out<<"\n";}cout<<"ANSWER "<<q<<endl;return 0;}}
 cout<<argv[2]<<" k "<<K<<" cases "<<total<<" nodes "<<nodes<<" maxpool "<<maxpool<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
