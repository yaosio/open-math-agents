#include<bits/stdc++.h>
using namespace std;int n=50,root=0;vector<int>N[50],closed[50],rows[50];int C[50],ct[50][7],bad=0,W[50][7];long long cost=0;
int id(int a,int i,int j){return (a*5+i)*5+(j%5+5)%5;}
void adj(int u,int c,int d){auto &x=ct[u][c];if(x==0){bad--;cost-=W[u][c];}x+=d;assert(x>=0);if(x==0){bad++;cost+=W[u][c];}}
void sw(int x,int y){int a=C[x],b=C[y];if(a==b)return;for(int u:rows[x]){adj(u,a,-1);adj(u,b,1);}for(int u:rows[y]){adj(u,b,-1);adj(u,a,1);}swap(C[x],C[y]);}
void init(mt19937&r){vector<int>L;for(int c=0;c<7;c++)for(int j=0;j<7;j++)L.push_back(c);shuffle(L.begin(),L.end(),r);for(int u=1;u<50;u++)C[u]=L[u-1];memset(ct,0,sizeof(ct));bad=cost=0;for(int u=1;u<50;u++){for(int c=0;c<7;c++){W[u][c]=1;bad++;cost++;}for(int v:closed[u])adj(u,C[v],1);}}
void save(string f){vector<pair<int,int>>E;for(int u=0;u<50;u++)for(int v:N[u])if(u<v)E.emplace_back(u,v);for(int c=0;c<7;c++)E.emplace_back(50,51+c);E.emplace_back(0,50);for(int u=1;u<50;u++)E.emplace_back(u,51+C[u]);assert(E.size()==232);uint64_t A[58]{};for(auto[u,v]:E){A[u]|=1ULL<<v;A[v]|=1ULL<<u;}int b=0;for(int u=0;u<58;u++){assert(__builtin_popcountll(A[u])==8);for(int v=0;v<u;v++)if(!(A[u]>>v&1)&&!(A[u]&A[v]))b++;}assert(b==bad);ofstream o(f);o<<"58 232\n";for(auto[u,v]:E)o<<u<<" "<<v<<"\n";}
int main(int ac,char**av){int seed=atoi(av[1]),steps=atoi(av[2]);mt19937 rng(seed);for(int a=0;a<2;a++)for(int i=0;i<5;i++)for(int j=0;j<5;j++){int u=id(a,i,j);N[u].push_back(id(a,i,j+1+a));N[u].push_back(id(a,i,j-1-a));for(int l=0;l<5;l++)N[u].push_back(id(1-a,l,j+(a?-1:1)*i*l));if(u!=0){closed[u]=N[u];closed[u].push_back(u);erase(closed[u],0);for(int v:closed[u])rows[v].push_back(u);}}
auto t=chrono::steady_clock::now();init(rng);int best=bad,stall=0,tabu[50][50]{};cout<<"initial "<<best<<endl;
for(int it=1;it<=steps;it++){vector<pair<int,int>>B;for(int u=1;u<50;u++)for(int c=0;c<7;c++)if(!ct[u][c])B.emplace_back(u,c);if(B.empty()){save("answer-hs-local.txt");return 0;}auto[u,c]=B[rng()%B.size()];int bv=0,bw=0,ties=0;long long val=LLONG_MAX;for(int v:closed[u])for(int w=1;w<50;w++)if(C[w]==c){sw(v,w);long long s=cost*100+bad;bool ban=tabu[v][w]>it;if((!ban||bad<best)&&(s<val||(s==val&&rng()%++ties==0))){bv=v;bw=w;if(s<val){val=s;ties=1;}}sw(v,w);}
 if(!ties)continue;sw(bv,bw);tabu[bv][bw]=tabu[bw][bv]=it+5+rng()%6;
 if(bad<best){best=bad;stall=0;cout<<"best "<<best<<" step "<<it<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;save("best-hs-"+to_string(seed)+".txt");}else stall++;
 if(it%100==0){for(int i=1;i<50;i++)for(int c=0;c<7;c++)if(!ct[i][c]){W[i][c]++;cost++;}}
 if(stall>30000){init(rng);stall=0;memset(tabu,0,sizeof(tabu));}
}cout<<"END best "<<best<<endl;}
