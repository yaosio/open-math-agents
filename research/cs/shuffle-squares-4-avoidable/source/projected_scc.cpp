#define main orig_main
#include "projected_free.cpp"
#undef main
string canon(string s){
 bool flip0=false,flip2=false,done0=false,done2=false;
 for(char &c:s){if(c<'2'){if(!done0){done0=true;flip0=c=='1';}if(flip0)c='0'+('1'-c);}
 else{if(!done2){done2=true;flip2=c=='3';}if(flip2)c='2'+('3'-c);}}return s;
}
struct SCC{
 vector<vector<int>> g,h;vector<int> cid,ord;vector<char> v;vector<int> sz;
 SCC(int n):g(n),h(n),cid(n,-1),v(n){}
 void add(int a,int b){g[a].push_back(b);h[b].push_back(a);}
 void dfs(int i){v[i]=1;for(int j:g[i])if(!v[j])dfs(j);ord.push_back(i);}
 void rdfs(int i,int c){cid[i]=c;sz[c]++;for(int j:h[i])if(cid[j]<0)rdfs(j,c);}
 void calc(){for(int i=0;i<(int)g.size();i++)if(!v[i])dfs(i);reverse(ord.begin(),ord.end());for(int i:ord)if(cid[i]<0){sz.push_back(0);rdfs(i,sz.size()-1);}}
};
int main(int argc,char**argv){
 int N=atoi(argv[1]);vector<string>F{""},G;
 for(int n=1;n<=N;n++){
  auto t=chrono::steady_clock::now();
  G.clear();uint64_t proj=0;for(auto&w:F)for(char c='0';c<='3';c++){
   if(c=='1'&&w.find('0')==string::npos)continue;
   if(c=='3'&&w.find('2')==string::npos)continue;
   auto z=w+c;if(badProj(z))continue;proj++;if(bad(z))continue;G.push_back(z);
  }
  unordered_map<string,int>m;vector<pair<int,int>> E;
  auto id=[&](string s){auto z=canon(s);auto [it,add]=m.emplace(z,m.size());return it->second;};
  for(auto&w:G){int a=id(w.substr(0,n-1)),b=id(w.substr(1));E.emplace_back(a,b);}
  SCC sc(m.size());for(auto [a,b]:E)sc.add(a,b);sc.calc();
  F.clear();set<int> comps;int largest=0;for(int i=0;i<(int)E.size();i++){auto [a,b]=E[i];if(sc.cid[a]==sc.cid[b]){F.push_back(G[i]);int c=sc.cid[a];comps.insert(c);largest=max(largest,sc.sz[c]);}}
  cout<<n<<" raw "<<G.size()<<" SCC-internal "<<F.size()<<" cyclic SCCs "<<comps.size()<<" largest "<<largest<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
  if(F.empty()){cout<<"NO INFINITE REFINEMENT with squarefree projection"<<endl;break;}
  if(n%5==0){ofstream out("/tmp/shuffle4-proj-scc-"+to_string(n)+".txt");for(auto&w:F)out<<w<<"\n";}
  if(F.size()>1000000){cout<<"CAP"<<endl;break;}
 }
}
