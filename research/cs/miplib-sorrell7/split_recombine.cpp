#include<bits/stdc++.h>
using namespace std;
bool bad(int a,int b){return max(__builtin_popcount((unsigned)(a&~b)),__builtin_popcount((unsigned)(b&~a)))<=1;}
struct Parent{vector<int>v;array<uint64_t,16>mask{};};
int main(int ac,char**av){long long trials=atoll(av[1]);mt19937 rng(44189);set<vector<int>>uniq;vector<Parent>P;
 for(int i=2;i<ac;i++){ifstream f(av[i]);string line;while(getline(f,line)){istringstream s(line);vector<int>V;int w;while(s>>w)V.push_back(w);if(V.empty())continue;sort(V.begin(),V.end());if(!uniq.insert(V).second)continue;for(int i=0;i<(int)V.size();i++)for(int j=0;j<i;j++)assert(!bad(V[i],V[j]));Parent p;p.v=V;for(int x:V)p.mask[x/64]|=1ULL<<(x%64);P.push_back(p);}}
 int n=P.size();cout<<"parents "<<n<<endl;vector<vector<int>>cross(1024);for(int a=0;a<1024;a++){cross[a].push_back(a);for(int q=a;q;q&=q-1)cross[a].push_back(a^(q&-q));}
 long long exact=0,reject=0;int best=198;auto t=chrono::steady_clock::now();
 auto test=[&](Parent const&A,Parent const&B)->bool{
  int maxmatch=int(A.v.size()+B.v.size())-199;if(maxmatch<0)return false;auto avail=B.mask;int m=0;
  for(int a:A.v){for(int b:cross[a])if(avail[b/64]>>(b%64)&1){avail[b/64]&=~(1ULL<<(b%64));if(++m>maxmatch){reject++;return false;}break;}}
  exact++;array<int,1024>ma,mb,seen;ma.fill(-1);mb.fill(-1);seen.fill(0);int stamp=0;
  auto aug=[&](auto&&self,int a)->bool{for(int b:cross[a])if((B.mask[b/64]>>(b%64)&1)&&seen[b]!=stamp){seen[b]=stamp;int z=mb[b];if(z<0||self(self,z)){mb[b]=a;ma[a]=b;return true;}}return false;};
  m=0;for(int a:A.v){stamp++;if(aug(aug,a)&&++m>maxmatch)return false;}
  array<bool,1024>L{},R{};vector<int>Q;for(int a:A.v)if(ma[a]<0){L[a]=true;Q.push_back(a);}
  for(size_t i=0;i<Q.size();i++){int a=Q[i];for(int b:cross[a])if((B.mask[b/64]>>(b%64)&1)&&ma[a]!=b&&!R[b]){R[b]=true;if(mb[b]>=0&&!L[mb[b]]){L[mb[b]]=true;Q.push_back(mb[b]);}}}
  vector<int>Z;for(int a:A.v)if(L[a])Z.push_back(a);for(int b:B.v)if(!R[b])Z.push_back(b|1024);
  assert(Z.size()>=199);for(int i=0;i<(int)Z.size();i++)for(int j=0;j<i;j++)assert(!bad(Z[i],Z[j]));
  ofstream o("answer-recombine.txt");for(int w:Z)for(int j=10;j>=-1;j--)if(j<0)o<<"\n";else o<<(w>>j&1);cout<<"FOUND "<<Z.size()<<endl;return true;
 };
 for(long long t0=0;t0<trials;t0++){auto&A=P[rng()%n];auto&B=P[rng()%n];
  if(t0%4==0){Parent C;bool inv=rng()&1;array<int,10>p;iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng);for(int w:B.v){int x=0;for(int i=0;i<10;i++)if(w>>i&1)x|=1<<p[i];if(inv)x^=1023;C.v.push_back(x);C.mask[x/64]|=1ULL<<(x%64);}if(test(A,C))return 0;}
  else if(test(A,B))return 0;
  if(t0%1000000==999999)cout<<"trials "<<t0+1<<" greedy rejects "<<reject<<" exact "<<exact<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<"DONE "<<trials<<" trials greedy rejects "<<reject<<" exact "<<exact<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
