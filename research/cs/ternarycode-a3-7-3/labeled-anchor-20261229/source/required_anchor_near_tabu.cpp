// Constructive, bounded anchor-guided search. Fix eight mandatory words,
// explore unseen structural classes; no failed run is a proof.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;unsigned packed[N];vector<int>nb[N];static unsigned short W[N][N];int hd(int a,int b){unsigned z=packed[a]^packed[b];return __builtin_popcount((z|(z>>1))&0x5555);}
struct State{vector<int>A,allowed;array<bool,N>in{},fixed{};array<int,N>cnt{},score{},tabu{};int E=0,iter=0;mt19937 rng;State(int seed):rng(seed){}
 void put(int x){assert(!in[x]);in[x]=true;A.push_back(x);E+=cnt[x];for(int y:nb[x]){cnt[y]++;score[y]+=W[x][y];}}
 void del(int x){assert(in[x]&&!fixed[x]);in[x]=false;E-=cnt[x];for(int y:nb[x]){cnt[y]--;score[y]-=W[x][y];}auto i=find(A.begin(),A.end(),x);*i=A.back();A.pop_back();}
 void penalty(){for(int x:A)for(int y:nb[x])if(in[y]&&x<y){if(W[x][y]<1000){W[x][y]++;W[y][x]++;score[x]++;score[y]++;}}}
 void save(string path){ofstream f(path);for(int x:A){string w(7,'0');for(int j=6;j>=0;j--)w[j]='0'+x%3,x/=3;f<<w<<"\n";}}
 int choose(){int best=INT_MAX,n=0,out=-1;for(int j:allowed)if(!in[j]){int z=cnt[j];if(z<best)best=z,n=1,out=j;else if(z==best&&rng()%++n==0)out=j;}return out;}
};
int main(int ac,char**av){int seconds=atoi(av[1]);for(int i=0;i<N;i++){int x=i;for(int j=0;j<7;j++)packed[i]|=(x%3)<<(2*j),x/=3;}for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(hd(i,j)<3)nb[i].push_back(j),nb[j].push_back(i),W[i][j]=W[j][i]=1;
 int id;array<int,8>B;int global=INT_MAX;while(cin>>id){for(int&x:B)cin>>x;for(int i=0;i<N;i++)for(int j:nb[i])W[i][j]=1;State s(20261229+id);for(int x:B)s.put(x),s.fixed[x]=true;assert(s.E==0);
  for(int j=0;j<N;j++)if(!s.in[j]&&!s.cnt[j])s.allowed.push_back(j);
  int firstConflict=100;if(ac>2){ifstream near(av[2]);string w;while(near>>w){int x=stoi(w,nullptr,3);if(!s.in[x]){assert(find(s.allowed.begin(),s.allowed.end(),x)!=s.allowed.end());s.put(x);}}assert(s.A.size()==100);}while(s.A.size()<100){int x=s.choose();if(s.cnt[x]&&firstConflict==100)firstConflict=s.A.size();s.put(x);}int best=s.E;vector<int>base=s.A,bestA=s.A;auto t=chrono::steady_clock::now();long long steps=0,one=0;int since=0;vector<vector<int>>nearSaved;
  while(chrono::duration<double>(chrono::steady_clock::now()-t).count()<seconds){++steps;++s.iter;if(s.E==1){one++;if(nearSaved.size()<64){bool novel=true;for(auto&q:nearSaved){int common=0;for(int x:q)common+=s.in[x];if(common>=92){novel=false;break;}}if(novel){nearSaved.push_back(s.A);s.save("/tmp/a373-anchor-"+to_string(id)+"-near-"+to_string(nearSaved.size())+".txt");cout<<"near "<<nearSaved.size()<<" step "<<steps<<endl;}}}if(!s.E){for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(hd(s.A[i],s.A[j])>=3);s.save("/tmp/a373-ANSWER.txt");cout<<"ANSWER verified anchor "<<id<<endl;return 0;}
   if(s.E<best){best=s.E;since=0;bestA=s.A;if(best<global){global=best;cout<<"global best defects "<<best<<" anchor "<<id<<" step "<<steps<<endl;}if(best<=2){s.save("/tmp/a373-anchor-near-"+to_string(id)+".txt");}}else since++;
   int x=-1;if(s.rng()%100>=12){int bm=-1,n=0;for(int v:s.A)if(!s.fixed[v]&&s.cnt[v]){int z=s.score[v]+4*s.cnt[v];if(z>bm)bm=z,x=v,n=1;else if(z==bm&&s.rng()%++n==0)x=v;}}
   if(x<0){do{x=s.A[s.rng()%s.A.size()];}while(s.fixed[x]);}
   if(since%20==19)s.penalty();s.del(x);int y=-1,bm=INT_MAX,n=0;for(int j:s.allowed)if(!s.in[j]&&j!=x){int ne=s.E+s.cnt[j];if(s.tabu[j]>s.iter&&ne>=best)continue;int z=s.score[j]+4*s.cnt[j];if(z<bm)bm=z,y=j,n=1;else if(z==bm&&s.rng()%++n==0)y=j;}if(y<0)y=x;s.put(y);s.tabu[x]=s.iter+7+s.rng()%31;
   if(since>20000){vector<int>del;for(int v:s.A)if(!s.fixed[v])del.push_back(v);for(int v:del)s.del(v);const auto& restart=nearSaved.empty()?bestA:nearSaved[s.rng()%nearSaved.size()];for(int v:restart)if(!s.fixed[v])s.put(v);for(int i=0;i<N;i++)s.tabu[i]=0;since=0;for(int i=0;i<N;i++)for(int j:nb[i])if(i<j){int d=(W[i][j]-1)/2;W[i][j]-=d;W[j][i]-=d;if(s.in[i])s.score[j]-=d;if(s.in[j])s.score[i]-=d;}}
  }cout<<"anchor "<<id<<" first greedy "<<firstConflict<<" best defects "<<best<<" steps "<<steps<<" eligible "<<s.allowed.size()<<" one visits "<<one<<" novel near "<<nearSaved.size()<<endl;
 }
}
