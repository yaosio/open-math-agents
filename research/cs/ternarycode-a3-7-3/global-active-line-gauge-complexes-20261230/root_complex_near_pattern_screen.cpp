// Count actual local patterns of independently valid99 codes. A guard
// near miss has exactly one unfulfilled threshold among its support
// faces. This is only search-priority guidance; no exclusion based on
// statistical score. All selected guard clauses have separate parity proof.
#include<bits/stdc++.h>
using namespace std;using M=uint64_t;
int main(){
 int ix[128];fill(ix,ix+128,-1);int id=0;for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)for(int c=b+1;c<7;c++)ix[(1<<a)|(1<<b)|(1<<c)]=id++;
 int W[2187][7];for(int x=0;x<2187;x++){int z=x;for(int k=6;k>=0;k--)W[x][k]=z%3,z/=3;}
 int n;cin>>n;map<pair<M,M>,int>Q;map<pair<int,int>,int>hist;int count=0;
 for(int i=0;i<n;i++){vector<int>C(99);for(int&x:C)cin>>x;for(int x:C){int seen[35]={};for(int y:C)if(x!=y){int d=0;for(int k=0;k<7;k++)if(W[x][k]!=W[y][k])d|=1<<k;if(ix[d]>=0)seen[ix[d]]++;}M a=0,f=0;for(int k=0;k<35;k++){assert(seen[k]<=2);if(seen[k])a|=1ULL<<k;if(seen[k]==2)f|=1ULL<<k;}hist[{__builtin_popcountll(a),__builtin_popcountll(f)}]++;Q[{a,f}]++;count++;}}
 vector<tuple<M,M,int,int>>P;ifstream g("/tmp/a373-root-closed-complexes.txt");M z,p;while(g>>z>>p){int f=__builtin_popcountll(z);P.emplace_back(z,z&~p,f,__builtin_popcountll(z&~p));}
 vector<int>score(P.size(),0);map<int,long long>near;long long tested=0;
 for(auto[af,n]:Q){auto[a,f]=af;int na=__builtin_popcountll(a),nf=__builtin_popcountll(f);if(na<5||nf<3)continue;
  for(int i=0;i<(int)P.size();i++){auto[z,p,k,r]=P[i];if(na<k-1||nf<r-1)continue;int b=__builtin_popcountll(z&~a);if(b>1)continue;b+=__builtin_popcountll(p&a&~f);if(b==0){cerr<<"IMPOSSIBLE known99 guard violation"<<endl;abort();}if(b==1)score[i]+=n,near[k]+=n;tested++;}
 }
 vector<int>order(P.size());iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[&](int i,int j){return score[i]>score[j];});
 ofstream out("/tmp/a373-root-closed-complex-priority.txt");for(int i:order)if(score[i]>0){auto[z,p,k,r]=P[i];out<<z<<" "<<(z&~p)<<" "<<score[i]<<"\n";}
 cout<<"roots "<<count<<" unique "<<Q.size()<<" tested "<<tested<<" nonzero patterns "<<count_if(score.begin(),score.end(),[](int v){return v>0;})<<"\n";for(auto[k,v]:near)cout<<k<<" near hits "<<v<<"\n";for(auto[k,v]:hist)if(k.second>=3)cout<<"active "<<k.first<<" full "<<k.second<<" roots "<<v<<"\n";
}
