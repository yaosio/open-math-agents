// Exact quotient: delete one coordinate; residual swap edges demand opposite
// colors, residual containment edges pin smaller=0, larger=1.
#include<bits/stdc++.h>
using namespace std;constexpr int N=1024;
bool bad(int a,int b){return max(__builtin_popcount((unsigned)(a&~b)),__builtin_popcount((unsigned)(b&~a)))<=1;}
struct State{
 vector<int>V;array<bool,N>in{};array<int,N>comp,par,pin;int freeCount,components;
 void add(int x){assert(!in[x]);in[x]=true;V.push_back(x);}
 void del(int x){assert(in[x]);in[x]=false;V.erase(find(V.begin(),V.end(),x));}
};
vector<vector<int>>sw(N),inc(N),downward(N);
bool build(State&s){
 s.comp.fill(-1);s.pin.fill(-1);s.freeCount=0;s.components=0;
 for(int v:s.V)if(s.comp[v]<0){int c=s.components++;vector<int>Q={v};s.comp[v]=c;s.par[v]=0;
  for(size_t i=0;i<Q.size();i++){int x=Q[i];for(int y:sw[x])if(s.in[y]){
   if(s.comp[y]<0){s.comp[y]=c;s.par[y]=s.par[x]^1;Q.push_back(y);}
   else if(s.par[y]==s.par[x])return false;
  }}
 }
 auto set=[&](int x,int col){int c=s.comp[x],p=col^s.par[x];if(s.pin[c]>=0&&s.pin[c]!=p)return false;s.pin[c]=p;return true;};
 for(int x:s.V)for(int y:inc[x])if(s.in[y]&&(!set(x,0)||!set(y,1)))return false;
 for(int c=0;c<s.components;c++)s.freeCount+=s.pin[c]<0;return true;
}
bool can(State const&s,int x){
 if(s.in[x])return false;
 int fixed=-1;
 for(int y:inc[x])if(s.in[y]){fixed=0;break;}
 for(int y:downward[x])if(s.in[y]){if(fixed==0)return false;fixed=1;break;}
 // Components touched are at most the local swap/containment degree.
 for(int a=0;a<2;a++){
  if(fixed>=0&&a!=fixed)continue;
  int C[40],P[40],n=0;bool ok=true;
  auto req=[&](int y,int col){int c=s.comp[y],p=col^s.par[y];if(s.pin[c]>=0)return s.pin[c]==p;
   for(int i=0;i<n;i++)if(C[i]==c)return P[i]==p;C[n]=c;P[n++]=p;return true;};
  for(int y:sw[x])if(s.in[y]&&!req(y,a^1)){ok=false;break;}
  if(!ok)continue;
  for(int y:inc[x])if(s.in[y]&&!req(y,1)){ok=false;break;}
  if(!ok)continue;
  for(int y:downward[x])if(s.in[y]&&!req(y,0)){ok=false;break;}
  if(ok)return true;
 }
 return false;
}
int main(int ac,char**av){
 int coord=atoi(av[1]),seed=atoi(av[2]),mode=atoi(av[3]),steps=atoi(av[4]);mt19937 rng(seed);
 for(int x=0;x<N;x++){for(int i=0;i<10;i++)if(x>>i&1){downward[x].push_back(x^(1<<i));for(int j=0;j<10;j++)if(!(x>>j&1))sw[x].push_back(x^(1<<i)^(1<<j));}else inc[x].push_back(x|(1<<i));}
 State s;ifstream f("baseline-198.txt");string w;while(f>>w){int a=stoi(w,nullptr,2),x=(a&((1<<coord)-1))|((a>>(coord+1))<<coord);s.add(x);}
 assert(build(s));auto t=chrono::steady_clock::now();cout<<"init size "<<s.V.size()<<" swap components "<<s.components<<" free "<<s.freeCount<<endl;
 auto save=[&](State const&z){vector<int>W;for(int x:z.V){int c=z.pin[z.comp[x]];if(c<0)c=0;int b=c^z.par[x];W.push_back((x&((1<<coord)-1))|((x>>coord)<<(coord+1))|(b<<coord));}
  assert(W.size()>=199);for(int i=0;i<(int)W.size();i++)for(int j=0;j<i;j++)assert(!bad(W[i],W[j]));ofstream o("answer-recolor-"+to_string(seed)+".txt");for(int a:W)for(int j=10;j>=-1;j--)if(j<0)o<<"\n";else o<<(a>>j&1);
 };
 auto candidates=[&](State const&z){vector<int>R;for(int x=0;x<N;x++)if(can(z,x))R.push_back(x);return R;};
 if(mode==1||mode==2){
  State init=s;long long cases=0,nodes=0;
  auto rec=[&](auto&&self,State&z,vector<int>const&R,int pos,int need)->bool{
   nodes++;if(!need){save(z);return true;}for(int i=pos;i<(int)R.size();i++){
    if(int(R.size())-i<need)return false;int x=R[i];if(!can(z,x))continue;
    State q=z;q.add(x);assert(build(q));if(self(self,q,R,i+1,need-1))return true;}
   return false;};
  for(int i=0;i<(int)init.V.size();i++){for(int j=(mode==1?i:i+1);j<(int)init.V.size();j++){
    State z=init;z.del(init.V[i]);if(mode==2)z.del(init.V[j]);assert(build(z));auto R=candidates(z);cases++;
    if(int(R.size())>=mode+1&&rec(rec,z,R,0,mode+1)){cout<<"FOUND cases "<<cases<<" nodes "<<nodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return 0;}
    if(mode==1)break;
  }}
  cout<<"EXACT cases "<<cases<<" nodes "<<nodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return 0;
 }
 State best=s;int good=0,neut=0;
 for(int it=0;it<steps;it++){
  State z=s;int k=1+rng()%5;while(k--)z.del(z.V[rng()%z.V.size()]);assert(build(z));
  while(true){auto R=candidates(z);if(R.empty())break;int x=R[rng()%R.size()];z.add(x);assert(build(z));if(z.V.size()>=199){save(z);cout<<"FOUND steps "<<it<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return 0;}}
  int gap=int(s.V.size())-int(z.V.size());if(gap<=0||(gap==1&&rng()%100==0)||(gap==2&&rng()%1000==0)){good++;neut+=gap==0;s=move(z);if(s.V.size()>best.V.size())best=s;}
  if(it%10000==9999){if(s.V.size()<best.V.size()&&rng()%2)s=best;cout<<"steps "<<it+1<<" best "<<best.V.size()<<" current "<<s.V.size()<<" free "<<s.freeCount<<" accepted "<<good<<" neutral "<<neut<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
 }
 cout<<"END best "<<best.V.size()<<" steps "<<steps<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
