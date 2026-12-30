// Constructive local-search heuristic using independently proved global
// overlap caps. Maintain exact current conflicts and overlap excess.
// Preserve one normalized 5-word fiber. Once outside all forbidden
// neighborhoods, never re-enter. Actual zero-conflict witness checked.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;constexpr int N=2187;unsigned pack[N];vector<int>NB[N];static bool bad[N][N];
int hd(int a,int b){unsigned x=pack[a]^pack[b];return __builtin_popcount((x|(x>>1))&0x5555);}
int main(int argc,char**argv){
 ifstream g(argv[1]),f(argv[2]);int m;g>>m;assert(m<=64);vector<int>cap(m);vector<U>M(N);
 for(int i=0;i<m;i++){int size;g>>cap[i]>>size;assert(size<=100);for(int j=0;j<size;j++){int x;g>>x;M[x]|=1ULL<<i;}}
 for(int i=0;i<N;i++){int x=i;for(int j=0;j<7;j++)pack[i]|=(x%3)<<(2*j),x/=3;}
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(hd(i,j)<3)bad[i][j]=true,NB[i].push_back(j);
 int n;f>>n;mt19937 rng(argc>4?atoi(argv[4]):113);int steps=atoi(argv[3]);int best_global=INT_MAX;
 for(int k=0;k<n;k++){
  vector<int>A(100),fixed(5);for(int&x:A)f>>x;for(int&x:fixed)f>>x;
  bool selected[N]={},locked[N]={};int count[N]={},tabu[N]={};vector<int>ov(m);int conflicts=0;
  for(int x:A){assert(!selected[x]);selected[x]=true;for(int y:NB[x])count[y]++;for(U q=M[x];q;q&=q-1)ov[__builtin_ctzll(q)]++;}
  for(int x:fixed){assert(selected[x]);locked[x]=true;}
  for(int i=0;i<100;i++)for(int j=i+1;j<100;j++)conflicts+=bad[A[i]][A[j]];
  int excess=0;for(int i=0;i<m;i++)excess+=max(0,ov[i]-cap[i]);
  int best=INT_MAX,best_excess=excess,reached=-1,stale=0,last_improve=0;vector<int>bestset;
  auto check=[&](){
   if(excess==0&&conflicts<best){best=conflicts;bestset=A;last_improve=0;if(reached<0)reached=stale;ofstream o("/tmp/a373-overlap-guided-"+to_string(argc>4?atoi(argv[4]):113)+"-best"+to_string(k)+".txt");for(int x:A)o<<x<<" ";o<<"\n";
    cout<<"seed "<<k<<" step "<<stale<<" outside all cuts best conflicts "<<best<<endl;
    if(best<best_global)best_global=best;
   }
   if(conflicts==0){assert(excess==0);for(int x:A)for(int y:A)if(x!=y)assert(hd(x,y)>=3);ofstream o("/tmp/a373-overlap-guided-ANSWER.txt");for(int x:A)o<<x<<" ";o<<"\n";cout<<"ACTUAL100 VERIFIED"<<endl;exit(0);}
  };
  check();
  for(stale=1;stale<=steps;stale++,last_improve++){
   U over=0,at=0;for(int j=0;j<m;j++){if(ov[j]>cap[j])over|=1ULL<<j;if(ov[j]>=cap[j])at|=1ULL<<j;}
   vector<int>eligible,broad;
   for(int i=0;i<100;i++)if(!locked[A[i]]){broad.push_back(i);if((excess>0&&(M[A[i]]&over))||(!excess&&count[A[i]]>1))eligible.push_back(i);}
   if(eligible.empty())eligible=broad;
   int Ui=eligible[rng()%eligible.size()];if(rng()%8==0)Ui=broad[rng()%broad.size()];int u=A[Ui];
   int bestscore=INT_MAX,vbest=-1,dc0=0,do0=0,ties=0;
   for(int v=0;v<N;v++)if(!selected[v]){
    int delta_o=-__builtin_popcountll((M[u]&~M[v])&over)+__builtin_popcountll((M[v]&~M[u])&at);
    if(excess==0&&delta_o>0)continue;
    int delta_c=count[v]-bad[u][v]-(count[u]-1);
    int score=4*delta_c+10*delta_o;
    if(tabu[v]>stale&&!(excess+delta_o==0&&conflicts+delta_c<best))continue;
    if(score<bestscore){bestscore=score;vbest=v;dc0=delta_c;do0=delta_o;ties=1;}
    else if(score==bestscore&&rng()%++ties==0){vbest=v;dc0=delta_c;do0=delta_o;}
   }
   if(vbest<0)continue;
   // Always take best available tabu move; non-improving steps permit escape.
   int v=vbest;selected[u]=false;selected[v]=true;A[Ui]=v;tabu[u]=stale+5+rng()%9;
   conflicts+=dc0;excess+=do0;for(int y:NB[u])count[y]--;for(int y:NB[v])count[y]++;
   for(U q=M[u]&~M[v];q;q&=q-1)ov[__builtin_ctzll(q)]--;
   for(U q=M[v]&~M[u];q;q&=q-1)ov[__builtin_ctzll(q)]++;
   assert(conflicts>=0&&excess>=0);best_excess=min(best_excess,excess);check();
   if(last_improve>=2500&&best!=INT_MAX)break;
  }
  cout<<"END seed "<<k<<" best outside conflicts "<<best<<" min excess "<<best_excess<<" steps "<<stale<<endl;
 }
 cout<<"END global best outside conflicts "<<best_global<<endl;
}
