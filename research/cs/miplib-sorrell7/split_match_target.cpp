#include<bits/stdc++.h>
using namespace std;
bool bad(int a,int b){return max(__builtin_popcount((unsigned)(a&~b)),__builtin_popcount((unsigned)(b&~a)))<=1;}
constexpr int N=1024;
struct Side{
 vector<int>v;array<uint8_t,N>in{},deg{};
 void add(int x,vector<vector<int>>const&E){assert(!in[x]&&!deg[x]);in[x]=1;v.push_back(x);for(int y:E[x])deg[y]++;}
 void del(int x,vector<vector<int>>const&E){assert(in[x]);in[x]=0;v.erase(find(v.begin(),v.end(),x));for(int y:E[x])deg[y]--;}
};
int main(int ac,char**av){
 int coord=atoi(av[1]),seed=atoi(av[2]),steps=atoi(av[3]);mt19937 rng(seed);vector<vector<int>>E(N),cross(N);
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(bad(i,j)){E[i].push_back(j);E[j].push_back(i);}
 for(int a=0;a<N;a++){cross[a].push_back(a);for(int b=a;b;b&=b-1)cross[a].push_back(a^(b&-b));}
 vector<vector<int>>rev(N);for(int a=0;a<N;a++)for(int b:cross[a])rev[b].push_back(a);vector<Side>S(2);ifstream f("baseline-198.txt");string s;auto expand=[&](int x,int b){return (x&((1<<coord)-1))|((x>>coord)<<(coord+1))|(b<<coord);};
 while(f>>s){int w=stoi(s,nullptr,2),b=w>>coord&1,x=(w&((1<<coord)-1))|((w>>(coord+1))<<coord);S[b].add(x,E);}
 array<int,N>matchA,matchB,seen;int stamp;
 auto matching=[&](){matchA.fill(-1);matchB.fill(-1);seen.fill(0);stamp=0;int m=0;
  auto aug=[&](auto&&self,int a)->bool{for(int b:cross[a])if(S[1].in[b]&&seen[b]!=stamp){seen[b]=stamp;int z=matchB[b];if(z<0||self(self,z)){matchB[b]=a;matchA[a]=b;return true;}}return false;};
  for(int a:S[0].v){stamp++;if(aug(aug,a))m++;}return m;
 };
 auto score=[&](){return int(S[0].v.size()+S[1].v.size())-matching();};
 auto save=[&](){matching();array<bool,N>ZA{},ZB{};vector<int>Q;for(int a:S[0].v)if(matchA[a]<0){ZA[a]=true;Q.push_back(a);}
  for(size_t i=0;i<Q.size();i++){int a=Q[i];for(int b:cross[a])if(S[1].in[b]&&matchA[a]!=b&&!ZB[b]){ZB[b]=true;int c=matchB[b];if(c>=0&&!ZA[c]){ZA[c]=true;Q.push_back(c);}}}
  vector<int>W;for(int a:S[0].v)if(ZA[a])W.push_back(expand(a,0));for(int b:S[1].v)if(!ZB[b])W.push_back(expand(b,1));
  assert(W.size()>=199);for(int i=0;i<(int)W.size();i++)for(int j=0;j<i;j++)assert(!bad(W[i],W[j]));
  sort(W.begin(),W.end());ofstream o("answer-split-walk-"+to_string(seed)+".txt");for(int w:W)for(int j=10;j>=-1;j--)if(j<0)o<<"\n";else o<<(w>>j&1);
 };
 long long singletonTotal=0,singletonChecked=0;
 auto scanone=[&]()->bool{
  int m=matching();array<bool,N>LA{},RB{},RA{},LB{};vector<int>Q;
  for(int a:S[0].v)if(matchA[a]<0){LA[a]=true;Q.push_back(a);}
  for(size_t i=0;i<Q.size();i++){int a=Q[i];for(int b:cross[a])if(S[1].in[b]&&matchA[a]!=b&&!RB[b]){RB[b]=true;if(matchB[b]>=0&&!LA[matchB[b]]){LA[matchB[b]]=true;Q.push_back(matchB[b]);}}}
  Q.clear();for(int b:S[1].v)if(matchB[b]<0){LB[b]=true;Q.push_back(b);}
  for(size_t i=0;i<Q.size();i++){int b=Q[i];for(int a:rev[b])if(S[0].in[a]&&matchB[b]!=a&&!RA[a]){RA[a]=true;if(matchA[a]>=0&&!LB[matchA[a]]){LB[matchA[a]]=true;Q.push_back(matchA[a]);}}}
  for(int b=0;b<2;b++){auto&z=S[b];auto expose=b?LB:LA;
   // Snapshot exposure; exact improvement from one size-preserving swap
   // is impossible if its removed vertex can be unmatched.
   for(int x=0;x<N;x++)if(!z.in[x]&&z.deg[x]==1){
    singletonTotal++;int y=-1;for(int v:E[x])if(z.in[v]){y=v;break;}assert(y>=0);if(expose[y])continue;
    singletonChecked++;z.del(y,E);z.add(x,E);int val=score();
    if(val>=199){save();return true;}
    z.del(x,E);z.add(y,E);
   }
  }
  return false;
 };
 auto fill=[&](Side&z){vector<int>R;for(int v=0;v<N;v++)if(!z.in[v]&&!z.deg[v])R.push_back(v);shuffle(R.begin(),R.end(),rng);for(int v:R)if(!z.in[v]&&!z.deg[v])z.add(v,E);};
 fill(S[0]);fill(S[1]);int cur=score(),best=cur;auto bestS=S;long long neutral=0,accepted=0;auto t=chrono::steady_clock::now();
 cout<<"initial "<<cur<<" parent sizes "<<S[0].v.size()<<" "<<S[1].v.size()<<endl;
 for(int it=0;it<steps;it++){
  if(cur==198&&it%50==0&&scanone()){cout<<"FOUND targeted one swap "<<it<<endl;return 0;}
  if(cur>=199){save();cout<<"FOUND "<<cur<<" step "<<it<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return 0;}
  int b=rng()%2;Side old=S[b];auto&z=S[b];
  if(rng()%5){
   vector<int>C;int minc=100;for(int k=0;k<32;k++){int x=rng()%N;if(z.in[x])continue;int d=z.deg[x];if(d<minc){C.clear();minc=d;}if(d==minc)C.push_back(x);}
   if(C.empty())continue;int x=C[rng()%C.size()];vector<int>D;for(int y:E[x])if(z.in[y])D.push_back(y);for(int y:D)z.del(y,E);z.add(x,E);fill(z);
  }else{
   int k=1+rng()%7;while(k--&&z.v.size())z.del(z.v[rng()%z.v.size()],E);fill(z);
  }
  int val=score();int gap=cur-val;
  // Plateau walk with rare bounded downhill moves; restart from best periodically.
  bool accept=gap<=0||(gap<=2&&rng()%1000< (gap==1?12:2));
  if(accept){accepted++;neutral+=(val==cur);cur=val;if(cur>best){best=cur;bestS=S;}}
  else z=move(old);
  if(it%10000==9999){if(cur<best&&rng()%2){S=bestS;cur=best;}cout<<"step "<<it+1<<" best "<<best<<" current "<<cur<<" neutral "<<neutral<<" accepted "<<accepted<<" one checked "<<singletonChecked<<"/"<<singletonTotal<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
 }
 if(cur>=199){save();cout<<"FOUND "<<cur<<endl;return 0;}cout<<"END best "<<best<<" steps "<<steps<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
