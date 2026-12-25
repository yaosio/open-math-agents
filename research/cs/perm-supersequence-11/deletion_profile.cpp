// Exact missing-permutation count for every possible single deletion of a
// COMPLETE word. The deleted occurrence is mandatory iff earliest and
// latest greedy embeddings place its distinct symbol at that occurrence.
#include<bits/stdc++.h>
using namespace std;constexpr int N=11,M=1<<N,MAX=128;using U=uint32_t;using UL=uint64_t;
struct Profile{U F[M][MAX],R[M][MAX];uint8_t nxt[MAX][N],nz[M][MAX],ns[M];int L;
 void calc(U D[M][MAX],vector<int>const&w){
  memset(D,0,sizeof(F));memset(ns,0,sizeof(ns));fill(nxt[L],nxt[L]+N,L+1);fill(nxt[L+1],nxt[L+1]+N,L+1);
  for(int p=L-1;p>=0;p--){memcpy(nxt[p],nxt[p+1],N);nxt[p][w[p]]=p+1;}
  D[0][0]=1;nz[0][0]=0;ns[0]=1;
  for(int m=1;m<M;m++){
   for(int q=m;q;q&=q-1){int x=__builtin_ctz(q),pr=m^(1<<x);for(int j=0;j<ns[pr];j++){int p=nz[pr][j],z=nxt[p][x];if(!D[m][z])nz[m][ns[m]++]=z;D[m][z]+=D[pr][p];}}
  }
  assert(D[M-1][L+1]==0);
  for(int m=0;m<M;m++)for(int p=1;p<=L+1;p++)D[m][p]+=D[m][p-1];
 }
 vector<UL> run(vector<int>const&w){L=w.size();assert(L<MAX-2);calc(F,w);auto z=w;reverse(z.begin(),z.end());calc(R,z);
  vector<int>before(L),after(L);int p[N];fill(p,p+N,-1);for(int j=0;j<L;j++){int x=w[j];before[j]=p[x];p[x]=j;}
  fill(p,p+N,L);for(int j=L-1;j>=0;j--){int x=w[j];after[j]=p[x];p[x]=j;}
  vector<UL>ret(L);for(int j=0;j<L;j++){int x=w[j],all=(M-1)^(1<<x),rj=L-1-j,rprev=L-1-after[j];UL a=0;for(int m=all;;m=(m-1)&all){
   U f=F[m][j]-(before[j]>=0?F[m][before[j]]:0);int u=all^m;U r=R[u][rj]-(rprev>=0?R[u][rprev]:0);a+=UL(f)*r;if(!m)break;
  }ret[j]=a;}return ret;
 }
 // Independent exact count of missing permutations of arbitrary length word.
 UL missing(vector<int> const&w){L=w.size();memset(F,0,sizeof(F));memset(ns,0,sizeof(ns));fill(nxt[L],nxt[L]+N,L+1);fill(nxt[L+1],nxt[L+1]+N,L+1);
  for(int p=L-1;p>=0;p--){memcpy(nxt[p],nxt[p+1],N);nxt[p][w[p]]=p+1;}
  F[0][0]=1;nz[0][0]=0;ns[0]=1;for(int m=1;m<M;m++){for(int q=m;q;q&=q-1){int x=__builtin_ctz(q),pr=m^(1<<x);for(int j=0;j<ns[pr];j++){int p=nz[pr][j],z=nxt[p][x];if(!F[m][z])nz[m][ns[m]++]=z;F[m][z]+=F[pr][p];}}}
  return F[M-1][L+1];
 }
};
Profile P;
string canon(vector<int>const&w){auto f=[](vector<int>v){int p[11];fill(p,p+11,-1);int k=0;string s;for(int x:v){if(p[x]<0)p[x]=k++;s+=char('A'+p[x]);}return s;};auto s=f(w);auto v=w;reverse(v.begin(),v.end());return min(s,f(v));}
int main(int ac,char**av){int mode=atoi(av[1]);UL best=ULLONG_MAX;long long checks=0;auto t=chrono::steady_clock::now();unordered_set<string>seen;vector<int>w;for(int a=2;a<ac;a++){ifstream f(av[a]);string line;while(getline(f,line)){w.clear();istringstream in(line);for(int v;in>>v;)w.push_back(v-1);if(w.size()!=101)continue;auto h=canon(w);if(!seen.insert(h).second)continue;auto R=P.run(w);checks++;
 if(mode==1){for(int j=0;j<(int)w.size();j++){auto z=w;z.erase(z.begin()+j);UL c=P.missing(z);assert(c==R[j]);}cout<<"independent exact deletion counts agreed for "<<av[a]<<" "<<w.size()<<" deletions"<<endl;continue;}
 int j=min_element(R.begin(),R.end())-R.begin();UL v=R[j];if(v<best){best=v;auto z=w;z.erase(z.begin()+j);assert(P.missing(z)==v);cout<<"BEST missing "<<best<<" word "<<checks<<" position "<<j<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;ofstream out("profile-best-"+to_string(best)+".txt");for(int x:z)out<<x+1<<" ";out<<"\n";ofstream full("profile-origin-"+to_string(best)+".txt");for(int x:w)full<<x+1<<" ";full<<"\n";if(!best)return 0;}
 if(checks%1000==0)cout<<"profiled "<<checks<<" best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }}cout<<"END words "<<checks<<" best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
