#include<bits/stdc++.h>
using namespace std;using V=vector<int>;using VS=vector<V>;
int maxk,limit=200000;bool capped=false;long long merges=0,transforms=0;int bound(int w){int a=abs(9-2*w);int v=min(16-2*a,32/a);return v-v%2;}
bool check(const V&n){
 int m=n.size(),k=__builtin_ctz((unsigned)m),L=256/m;
 for(int a=0;a<m;a++){if(n[a]>L)return false;int z=(9-k)*n[a];for(int i=0;i<k;i++)z+=n[a^(1<<i)];if(z<L)return false;}
 int z=0;for(int x:n)z+=x*(x-1)/2;if(z<2*(L-1-(9-k)*(8-k)/2))return false;
 for(int q=1;q<m;q++){int w=__builtin_popcount(q),d=w==1?9-k:w==2?1:0;int z=0;for(int a=0;a<m;a++)z+=n[a]*n[a^q];if(z<4*(L-d))return false;}
 return true;
}
VS extend(const V&h,int k){
 int half=h.size();vector<VS> layers(half);for(int i=0;i<half;i++){int w=1+__builtin_popcount(i),cap=bound(w);for(int a=(i==0?0:-cap);a<=cap;a+=2)layers[i].push_back({a});}
 for(int step=1;step<half;step*=2){
  V b(2*step);for(int j=0;j<2*step;j++)for(int i=j;i<half;i+=2*step)b[j]+=h[i];
  vector<VS> next;
  for(int i=0;i<(int)layers.size();i+=2){
   VS out;for(auto&a:layers[i])for(auto&c:layers[i+1]){
    merges++;V x(2*step);bool ok=true;for(int j=0;j<step;j++){int z=a[j]+c[j],y=a[j]-c[j];if(abs(z)>2*b[j]||((z-2*b[j])%4)||abs(y)>2*b[j+step]||((y-2*b[j+step])%4)){ok=false;break;}x[j]=z/2;x[j+step]=y/2;}
    if(ok){out.push_back(move(x));if((int)out.size()>limit){capped=true;return {};}}
   }next.push_back(move(out));
  }layers=move(next);
 }
 VS out;for(auto &g:layers[0]){transforms++;V n(2*half);bool ok=true;for(int i=0;i<half;i++){if(abs(g[i])>h[i]||((g[i]+h[i])%2)){ok=false;break;}n[i]=(h[i]+g[i])/2;n[i+half]=(h[i]-g[i])/2;}if(ok&&check(n))out.push_back(move(n));}
 return out;
}
int main(int argc,char**argv){maxk=atoi(argv[1]);if(argc>2)limit=atoi(argv[2]);VS cur={{32}};
 for(int k=1;k<=maxk;k++){
  VS out;int caps=0;merges=transforms=0;
  for(auto &h:cur){capped=false;VS n=extend(h,k);caps+=capped;for(auto &v:n){out.push_back(move(v));if(out.size()>1000000){cerr<<"GLOBAL CAP "<<k<<endl;return 0;}}}
  sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());
  cerr<<"k "<<k<<" parents "<<cur.size()<<" profiles "<<out.size()<<" transforms "<<transforms<<" merges "<<merges<<" caps "<<caps<<endl;
  if(caps)return 0;cur=move(out);
  if(cur.empty())return 0;
 }
 for(auto &n:cur){for(int x:n)cout<<x<<" ";cout<<'\n';}
}
