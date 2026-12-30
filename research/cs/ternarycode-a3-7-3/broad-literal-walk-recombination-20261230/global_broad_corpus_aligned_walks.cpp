// Constructive exploration in literal coordinates, so compatible novel
// single-swap walks can be recombined without losing alignment under
// canonical isometry. Each accepted walk code checked. Zero blockers
// would immediately yield size100; no claim of exhaustive walk search.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;static bool bad[N][N];vector<int>K[N];
int hd(int a,int b){int d=0;for(int j=0;j<7;j++,a/=3,b/=3)d+=a%3!=b%3;return d;}
using Code=array<int,99>;
int main(int ac,char**av){
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(hd(i,j)<3){bad[i][j]=bad[j][i]=1;K[i].push_back(j);K[j].push_back(i);}
 ifstream f(av[1],ios::binary);uint32_t n,done,base,m;long long edges;f.read((char*)&n,4);f.read((char*)&done,4);f.read((char*)&base,4);f.read((char*)&edges,8);f.read((char*)&m,4);for(uint32_t i=0;i<m;i++){uint32_t k;long long v;f.read((char*)&k,4);f.read((char*)&v,8);}
 vector<Code>Q(n);for(Code&S:Q)for(int&w:S){uint16_t v;f.read((char*)&v,2);w=v;}
 mt19937 rng(29391);int count;cin>>count;vector<int>ids(count);for(int&i:ids)cin>>i;vector<pair<int,Code>>out;auto t=chrono::steady_clock::now();long long visited=0;
 for(int id:ids){Code S=Q[id];bitset<N>origin;for(int w:S)origin.set(w);set<Code>literal;literal.insert(S);out.push_back({id,S});int best=99;
 for(int rep=0;rep<60;rep++){Code T=S;set<Code>seen;seen.insert(T);
  for(int step=0;step<80;step++){
   bitset<N>in;int c[N]={},u[N]={};for(int w:T){in.set(w);for(int x:K[w])c[x]++,u[x]=w;}
   vector<tuple<int,int,int>>opts;
   for(int x=0;x<N;x++)if(!in[x]){
    if(c[x]==0){vector<int>V(T.begin(),T.end());V.push_back(x);assert(set<int>(V.begin(),V.end()).size()==100);for(int a:V)for(int b:V)if(a!=b)assert(!bad[a][b]);ofstream o("/tmp/a373-broad-aligned-walk-ANSWER.txt");for(int a:V){array<int,7>z;for(int k=6;k>=0;k--)z[k]=a%3,a/=3;for(int k:z)o<<k;o<<endl;}cout<<"ACTUAL100 VERIFIED"<<endl;return 0;}
    if(c[x]==1){int p=origin[u[x]]-origin[x];opts.emplace_back(p,x,u[x]);}
   }
   if(opts.empty())break;shuffle(opts.begin(),opts.end(),rng);if(rng()%5!=0)stable_sort(opts.begin(),opts.end(),[](auto a,auto b){return get<0>(a)>get<0>(b);});
   bool ok=false;for(auto[p,x,u]:opts){Code C=T;auto v=find(C.begin(),C.end(),u);assert(v!=C.end());*v=x;sort(C.begin(),C.end());if(seen.insert(C).second){T=C;ok=true;break;}}
   if(!ok)break;visited++;int overlap=0;for(int x:T)overlap+=origin[x];
   best=min(best,overlap);
   if(overlap<=91&&(step%8==7||step==79)&&literal.insert(T).second){for(int i=0;i<99;i++)for(int j=0;j<i;j++)assert(!bad[T[i]][T[j]]);out.push_back({id,T});}
  }
 }
 cout<<"parent "<<id<<" literal codes "<<literal.size()<<" min overlap "<<best<<" walked "<<visited<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 ofstream o(av[2]);o<<out.size()<<endl;for(auto&[i,S]:out){o<<i;for(int w:S)o<<" "<<w;o<<endl;}
}
