#include<bits/stdc++.h>
using namespace std;using V=array<int,32>;int p[32],Q[32];V best;int bestQ[32];long long nodes=0;
void rec(int m,unsigned span){
 nodes++;if(m==32){V z;for(int i=0;i<32;i++)z[i]=p[Q[i]];if(z>best){best=z;copy(Q,Q+32,bestQ);}return;}
 array<int,32> mx;mx.fill(-1);vector<int>cand;
 for(int v=1;v<32;v++)if(!(span>>v&1)){
  array<int,32>b;b.fill(-1);for(int i=0;i<m;i++)b[i]=p[Q[i]^v];if(b>mx){mx=b;cand.clear();cand.push_back(v);}else if(b==mx)cand.push_back(v);
 }
 // Since every independent v can extend to a basis, maximal next block
 // is mandatory for any lexicographic maximum in this prefix.
 if(best[0]>=0){for(int i=0;i<m;i++){int v=p[Q[i]];if(v<best[i])return;if(v>best[i])break;if(i==m-1){for(int j=0;j<m;j++){if(mx[j]<best[m+j])return;if(mx[j]>best[m+j])break;}}}}
 for(int v:cand){unsigned s=span;for(int i=0;i<m;i++){Q[i+m]=Q[i]^v;s|=1u<<Q[i+m];}rec(m*2,s);}
}
int main(){string tag;set<V>out;int tot=0;while(cin>>tag){for(int&i:p)cin>>i;Q[0]=0;best.fill(-1);rec(1,1);assert(best[0]==p[0]);out.insert(best);tot++;for(int q:bestQ)cout<<q<<" ";cout<<'\n';}
 map<int,int>hist;for(auto&v:out)hist[2*v[0]]++;
 cerr<<"input "<<tot<<" classes "<<out.size()<<" canon nodes "<<nodes<<" fixed hist";for(auto[a,n]:hist)cerr<<" "<<a<<":"<<n;cerr<<endl;
}
