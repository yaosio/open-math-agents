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
 vector<Side>S(2);ifstream f("baseline-198.txt");string s;auto expand=[&](int x,int b){return (x&((1<<coord)-1))|((x>>coord)<<(coord+1))|(b<<coord);};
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
 auto fill=[&](Side&z){vector<int>R;for(int v=0;v<N;v++)if(!z.in[v]&&!z.deg[v])R.push_back(v);shuffle(R.begin(),R.end(),rng);for(int v:R)if(!z.in[v]&&!z.deg[v])z.add(v,E);};
 fill(S[0]);fill(S[1]);int cur=score(),best=cur;auto bestS=S;long long neutral=0,accepted=0;set<vector<int>> samplesSeen[2]; ofstream samples[2];for(int b=0;b<2;b++)samples[b].open("parent-samples-"+to_string(seed)+"-"+to_string(b)+".txt");auto t=chrono::steady_clock::now();
 cout<<"initial "<<cur<<" parent sizes "<<S[0].v.size()<<" "<<S[1].v.size()<<endl;
 for(int it=0;it<steps;it++){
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
  if(cur==198&&it%200==0)for(int b=0;b<2;b++)if(samplesSeen[b].size()<1000){auto Z=S[b].v;sort(Z.begin(),Z.end());if(samplesSeen[b].insert(Z).second){for(int w:Z)samples[b]<<w<<" ";samples[b]<<"\n";}}
  if(it%10000==9999){if(cur<best&&rng()%2){S=bestS;cur=best;}cout<<"step "<<it+1<<" best "<<best<<" current "<<cur<<" neutral "<<neutral<<" accepted "<<accepted<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
 }
 if(cur>=199){save();cout<<"FOUND "<<cur<<endl;return 0;}cout<<"END best "<<best<<" steps "<<steps<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
