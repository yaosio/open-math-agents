#include<bits/stdc++.h>
using namespace std;using B=bitset<1024>;int R[1024],g[1024],q[64];vector<pair<int,int>>planes;vector<int>target;
int cell(int x,int a,int b){return __builtin_parity(x&a)+2*__builtin_parity(x&b);}
int main(int argc,char**argv){ifstream out(argv[1]);string line;while(getline(out,line)){istringstream s(line);int id;s>>id;target.push_back(id);}for(int &x:R)cin>>x;for(int &x:g)cin>>x;int n;cin>>n;for(int i=0,a,b;i<n;i++){cin>>a>>b;planes.push_back({a,b});}int wt,id=0,c=0;
 while(cin>>wt){B inside;for(int &x:q){cin>>x;inside[x]=1;} // direct criterion, no mode-list enumeration
  vector<int>K;for(int v=0;v<1024;v++){bool orth=true;for(int z:q)if(__builtin_parity(v&(z^q[0]))){orth=false;break;}if(orth)K.push_back(v);}assert(K.size()==16);
  B covered;for(auto[a,b]:planes){bool possible=false;for(int x:{a,b,a^b}){
   // Check whether this character coset can carry a mode: every direction in its annihilator must have the prescribed slope.
   bool good=true,zero=false;for(int v:K){if(v==x)zero=true;if(g[x^v]!=g[x]*(1-2*__builtin_parity(v&q[0]))){good=false;break;}}
   if(good&&!zero){possible=true;break;}
  }if(possible)continue;
   int m[4]={};for(int x=0;x<1024;x++)if(!inside[x])m[cell(x,a,b)]+=R[x];bool bad=false;for(int i=0;i<4;i++)if(m[i]>(i?52:46))bad=true;if(bad)for(int x=0;x<1024;x++)if(!__builtin_parity(x&a)&&!__builtin_parity(x&b))covered.set(x);
  }
  if(!covered.all()){assert(c<(int)target.size()&&target[c++]==id);}id++;
 }
 assert(c==(int)target.size());cout<<"PASS direct robust test "<<id<<" representatives, "<<id-c<<" exclusions, "<<c<<" residual flats"<<endl;
}
