#include<bits/stdc++.h>
using namespace std;using V=vector<int>;using VS=vector<V>;
int bound(int w){int a=abs(9-2*w);int v=min(16-2*a,32/a);return v-v%2;}
bool check(const V&n){
 int m=n.size(),k=__builtin_ctz((unsigned)m),L=256/m;V W=n;
 for(int h=1;h<m;h*=2)for(int j=0;j<m;j+=2*h)for(int i=j;i<j+h;i++){int a=W[i],b=W[i+h];W[i]=a+b;W[i+h]=a-b;}
 for(int q=1;q<m;q++)if(abs(W[q])>bound(__builtin_popcount(q))||(__builtin_popcount(q)==1&&W[q]<0))return false;
 for(int a=0;a<m;a++){if(n[a]>L||n[a]<0)return false;int z=(9-k)*n[a];for(int i=0;i<k;i++)z+=n[a^(1<<i)];if(z<L)return false;}
 int z=0;for(int x:n)z+=x*(x-1)/2;if(z<2*(L-1-(9-k)*(8-k)/2))return false;
 for(int q=1;q<m;q++){int w=__builtin_popcount(q),d=w==1?9-k:w==2?1:0;int z=0;for(int a=0;a<m;a++)z+=n[a]*n[a^q];if(z<4*(L-d))return false;}
 return true;
}
int compress(int x,int j){return (x&((1<<j)-1))|((x>>(j+1))<<j);}
int main(int argc,char**argv){
 int k=atoi(argv[1]),maxk=atoi(argv[2]),m=1<<k;VS cur;
 while(true){V n(m);if(!(cin>>n[0]))break;for(int i=1;i<m;i++)cin>>n[i];cur.push_back(n);}
 for(;k<maxk;k++,m*=2){
  VS out;long long nodes=0,full=0;map<V,VS> index;
  // Every possible (k-1)-projection of the old k-profile, retaining its newest bit.
  // For chosen marginal p on k dims, last bit is the added coordinate.
  for(auto&p:cur){V z(m/2);for(int a=0;a<m/2;a++)z[a]=p[a]+p[a+m/2];index[z].push_back(p);}
  for(auto&h:cur){
   vector<VS> cand(k);for(int j=0;j<k;j++){V z(m/2);for(int a=0;a<m;a++)if(!(a>>j&1))z[compress(a,j)]=h[a]+h[a^(1<<j)];cand[j]=index[z];}
   vector<int>ord(k);iota(ord.begin(),ord.end(),0);sort(ord.begin(),ord.end(),[&](int a,int b){return cand[a].size()<cand[b].size();});
   vector<const V*> chosen(k,nullptr);
   // Check all edge equations in connected components, with integer interval
   // feasibility of the one free bipartite component value.
   auto feasible=[&](V &outx,bool complete){
    vector<int> off(m,INT_MAX),sign(m,0);int mask=0;for(int j=0;j<k;j++)if(chosen[j])mask|=1<<j;
    vector<pair<int,int>> range;
    for(int r=0;r<m;r++)if(off[r]==INT_MAX){off[r]=0;sign[r]=1;int lo=0,hi=h[r];queue<int>q;q.push(r);
     while(!q.empty()){int a=q.front();q.pop();for(int j=0;j<k;j++)if(mask>>j&1){int b=a^(1<<j),sum=(*chosen[j])[compress(a,j)],v=sum-off[a],s=-sign[a];if(off[b]!=INT_MAX){if(off[b]!=v||sign[b]!=s)return false;}else{off[b]=v;sign[b]=s;if(s==1){lo=max(lo,-v);hi=min(hi,h[b]-v);}else{lo=max(lo,v-h[b]);hi=min(hi,v);}if(lo>hi)return false;q.push(b);}}}
     range.emplace_back(lo,hi);
    }
    if(complete){assert(range.size()==1);for(int z=range[0].first;z<=range[0].second;z++){V n(2*m);for(int a=0;a<m;a++){n[a]=off[a]+sign[a]*z;n[a+m]=h[a]-n[a];}full++;if(check(n))out.push_back(move(n));}}
    return true;
   };
   function<void(int)> rec=[&](int d){nodes++;if(d==k){V x;feasible(x,true);return;}int j=ord[d];for(auto &p:cand[j]){chosen[j]=&p;V x;if(feasible(x,false))rec(d+1);chosen[j]=nullptr;}};
   rec(0);
  }
  sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());cerr<<"k "<<k+1<<" parents "<<cur.size()<<" profiles "<<out.size()<<" marginal nodes "<<nodes<<" full "<<full<<endl;
  cur=move(out);if(cur.empty())break;
 }
 for(auto &n:cur){for(int x:n)cout<<x<<" ";cout<<'\n';}
}
