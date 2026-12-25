// Exact checkpoint orbit compression. A global existence search need only
// retain one representative of identical rule-domain/OR-clause systems under
// coordinate permutations fixing the goal and reversal/XOR goal.
// No hash-only identity: full canonical byte strings are compared.
#include<bits/stdc++.h>
using namespace std;
struct Row{uint16_t a;vector<uint16_t>cl;};
using State=vector<Row>;
int n,L,g,au;
vector<State> read(string fn){ifstream f(fn);int count;f>>n>>L>>g>>au>>count;if(!f||count<0)abort();vector<State>out(count,State(2*n));for(auto&s:out)for(auto&r:s){int a,k;f>>a>>k;r.a=a;r.cl.resize(k);for(auto&c:r.cl){int t;f>>t;c=t;}}if(!f)abort();return out;}
void write(string fn,vector<State>const&v){ofstream f(fn);f<<n<<" "<<L<<" "<<g<<" "<<au<<" "<<v.size()<<"\n";for(auto&s:v)for(auto&r:s){f<<r.a<<" "<<r.cl.size();for(auto c:r.cl)f<<" "<<c;f<<"\n";}if(!f)abort();}
State rev(State const&s){
 State z(2*n);
 auto xorlit=[&](int p){return p^((g>>(p/2))&1);};
 for(int e=0;e<2*n;e++){
  int ee=xorlit(e^1);
  auto mask=[&](uint16_t m){uint16_t r=0;while(m){int p=__builtin_ctz((unsigned)m);m&=m-1;int q=p^(p/2==e/2);r|=1u<<xorlit(q);}return r;};
  z[ee].a=mask(s[e].a);for(auto c:s[e].cl)z[ee].cl.push_back(mask(c));
  sort(z[ee].cl.begin(),z[ee].cl.end());
 }
 return z;
}
struct Perm{array<int,14>lit;vector<uint16_t>mask;};
vector<Perm> makeperms(){vector<Perm>P;vector<int>p(n);iota(p.begin(),p.end(),0);do{bool ok=true;for(int i=0;i<n;i++)if((g>>i&1)!=(g>>p[i]&1))ok=false;if(!ok)continue;Perm a;a.mask.resize(1<<(2*n));for(int e=0;e<2*n;e++)a.lit[e]=2*p[e/2]+e%2;for(int m=1;m<(1<<(2*n));m++){int k=__builtin_ctz((unsigned)m);a.mask[m]=a.mask[m&(m-1)]|(1u<<a.lit[k]);}P.push_back(move(a));}while(next_permutation(p.begin(),p.end()));return P;}
string encode(State const&s,Perm const&p){
 array<int,14>inv{};for(int e=0;e<2*n;e++)inv[p.lit[e]]=e;
 string z;z.reserve(512);auto emit=[&](uint16_t c){z.push_back(c>>8);z.push_back(c&255);};
 for(int e=0;e<2*n;e++){auto&r=s[inv[e]];emit(p.mask[r.a]);z.push_back(r.cl.size());uint16_t c[64];int k=0;for(auto a:r.cl)c[k++]=p.mask[a];sort(c,c+k);for(int j=0;j<k;j++)emit(c[j]);}
 return z;
}
string canon(State const&s,vector<Perm>const&P){string best;auto r=rev(s);for(auto&x:P){for(auto*q:{&s,static_cast<State const*>(&r)}){string z=encode(*q,x);if(best.empty()||z<best)best=move(z);}}return best;}
bool implies(State const&a,State const&b){
 for(int e=0;e<2*n;e++){
  if(a[e].a&~b[e].a)return false;
  for(auto c:b[e].cl){bool ok=false;for(auto d:a[e].cl)if(!(d&~c)){ok=true;break;}if(!ok)return false;}
 }
 return true;
}
int main(int argc,char**argv){
 if(argc!=3)return 1;if(ifstream(argv[2]).good())return 2;
 auto t=chrono::steady_clock::now();auto S=read(argv[1]);auto P=makeperms();unordered_map<string,int>seen;vector<State>out;vector<int>origin;long long duplicate=0,dom=0;
 for(int i=0;i<(int)S.size();i++){string k=canon(S[i],P);auto it=seen.find(k);if(it!=seen.end()){duplicate++;cout<<"duplicate "<<i<<" -> "<<it->second<<"\n";continue;}seen.emplace(move(k),i);origin.push_back(i);out.push_back(S[i]);}
 // Cheap raw-label containment across representatives. Do not use a
 // digest-only comparison or assume all isomorphic dominances are found.
 vector<int>keep(out.size(),1);for(int i=0;i<(int)out.size();i++)if(keep[i])for(int j=0;j<(int)out.size();j++)if(i!=j&&keep[j]&&implies(out[i],out[j])){keep[i]=0;dom++;cout<<"covered "<<origin[i]<<" -> "<<origin[j]<<"\n";break;}
 vector<State>final;for(int i=0;i<(int)out.size();i++)if(keep[i])final.push_back(move(out[i]));write(argv[2],final);
 cout<<"DONE input "<<S.size()<<" perms "<<P.size()<<" duplicate "<<duplicate<<" dominance "<<dom<<" final "<<final.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
