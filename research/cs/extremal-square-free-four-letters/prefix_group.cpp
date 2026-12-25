#include <bits/stdc++.h>
using namespace std;using U=uint32_t;
struct W{int g,a,l,partner;vector<pair<int,int>>eq;};
int B,L,K,N,P,M;vector<W>wit;vector<vector<int16_t>>req;vector<vector<U>>pool;vector<int>word;long long nodes=0,branches=0,leaves=0,pruned=0,checked=0;
int oldpos(int x,int gap){return x<gap?x:x>gap?x-1:-1;}
void build(){P=4*(B+1);N=B+2*L-1;
 for(int g=0;g<=B;g++)for(int l=1;l<=L;l++)for(int a=max(0,g-2*l+1);a<=g;a++){W z;z.g=g;z.a=a;z.l=l;z.partner=-1;
  for(int j=0;j<l;j++){int x=oldpos(a+j,g),y=oldpos(a+j+l,g);if(x<0||y<0)z.partner=max(x,y);else z.eq.emplace_back(x,y);}
  assert(z.partner>=0);wit.push_back(move(z));}
 M=wit.size();req.assign(N,vector<int16_t>(M,-1));pool.resize(N+1);for(auto &v:pool)v.reserve(M);
 for(int id=0;id<M;id++){pool[0].push_back(id*16+15);for(auto[a,b]:wit[id].eq)req[b][id]=a;req[wit[id].partner][id]=-2;}
}
bool sf_append(){int n=word.size();for(int l=1;2*l<=n;l++){bool same=true;for(int i=n-2*l;i<n-l;i++)if(word[i]!=word[i+l]){same=false;break;}if(same)return false;}return true;}
bool dfs(int k,int safe){nodes++;int n=word.size();if(safe>=K){pruned++;return true;}if(n==N){leaves++;cout<<"COUNTEREXAMPLE "<<safe<<" ";for(int c:word)cout<<c;cout<<endl;return false;}
 for(int c=0;c<min(4,k+1);c++){word.push_back(c);if(!sf_append()){word.pop_back();continue;}branches++;auto&a=pool[n];auto&b=pool[n+1];b.clear();unsigned mask=0;int count=0,last=-1;
  for(U state:a){checked++;int id=state>>4,col=state&15;int r=req[n][id];if(r>=0&&word[r]!=c)continue;if(r==-2){col&=1u<<c;if(!col)continue;state=(state&~15u)|col;}b.push_back(state);int g=wit[id].g;if(g!=last){count+=__builtin_popcount(mask);mask=0;last=g;}mask|=col;}
  count+=__builtin_popcount(mask);
  if(!dfs(max(k,c+1),P-count))return false;word.pop_back();}
 return true;}
int main(int argc,char**argv){B=atoi(argv[1]);L=atoi(argv[2]);K=atoi(argv[3]);auto t=chrono::steady_clock::now();build();bool z=dfs(0,0);cout<<"B "<<B<<" L "<<L<<" K "<<K<<" result "<<z<<" geometries "<<M<<" nodes "<<nodes<<" pruned "<<pruned<<" leaves "<<leaves<<" active_checks "<<checked<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return !z;}
