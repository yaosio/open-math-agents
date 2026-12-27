#include<bits/stdc++.h>
using namespace std;using V=vector<int>;using VS=vector<V>;
int pop[8],id;
bool verify(V &n,int k){
 int m=1<<k,L=16/m;
 for(int h=0;h<m;h++)for(int z=0;z<8;z++){
  int singles=0,lines[3]={},t=0;
  if(!z){int c=0;for(int y=0;y<8;y++){int a=0;for(int x=0;x<m;x++)a+=n[y*m+x]*n[y*m+(x^h)];if(!h)a-=pop[y];c+=(y?2:1)*a/2;if(!h&&y&&pop[y])c++;}if(c<8*L-(h==0))return false;}
  else{
   for(int y=0;y<8;y++){int b=y^z;if(y>=b)continue;int c=0;for(int x=0;x<m;x++)c+=n[y*m+x]*n[b*m+(x^h)];if(!y)singles=c;else lines[t++]=c;}assert(t==3);
   int T=lines[0]+lines[1]+lines[2],odd=(lines[0]&1)+(lines[1]&1)+(lines[2]&1);int maxc=min(4*L,2*T);
   if((T==2*L&&odd==2)||(T==2*L-1&&odd==3))maxc--;
   if(singles+maxc<4*L)return false;
  }
 }
 for(int u=0;u<8;u++)for(int q=1;q<m;q++){int w=0;for(int y=0;y<8;y++)for(int a=0;a<m;a++)w+=(y?2:1)*n[y*m+a]*(1-2*((__builtin_popcount(u&y)+__builtin_popcount(q&a))&1));if(abs(w)>16)return false;}
 return true;
}
V margin(const V &v,int k,int j){int m=1<<k;V z(4*m);for(int y=0;y<8;y++)for(int a=0;a<m;a++){int b=(a&((1<<j)-1))|((a>>(j+1))<<j);z[y*m/2+b]+=v[y*m+a];}return z;}
int comp(int a,int b){return (a&((1<<b)-1))|((a>>(b+1))<<b);}
map<int,set<V>> read(string filename,int k){ifstream f(filename);string tag;int id;map<int,set<V>> M;while(f>>tag>>id){V n(8*(1<<k));for(int &x:n)f>>x;M[id].insert(n);}return M;}
int main(int argc,char**argv){
 int k=atoi(argv[1]);auto target=read(string("a50-rank3-proj")+to_string(k)+".txt",k);
 if(k==1){ifstream f("a50-rank3-involution-orbits.in");id=0;while(f>>pop[0]){pop[0]*=2;for(int y=1;y<8;y++)f>>pop[y];if(id>=4&&id<8){id++;continue;}
   set<V> out;V n(16);function<void(int)>rec=[&](int y){if(y==8){V best=n;for(int u=0;u<8;u++)for(int b=0;b<2;b++){V z=n;for(int j=0;j<8;j++)if((__builtin_popcount(u&j)+b)&1)swap(z[2*j],z[2*j+1]);best=min(best,z);}if(best==n&&verify(n,1))out.insert(n);return;}for(int a=0;a<=pop[y];a++){n[2*y]=a;n[2*y+1]=pop[y]-a;rec(y+1);}};rec(0);assert(out==target[id]);cout<<"PASS "<<k<<" id "<<id++<<" profiles "<<out.size()<<endl;
  }return 0;}
 auto prev=read(string("a50-rank3-proj")+to_string(k-1)+".txt",k-1);int m=1<<(k-1);
 for(auto &[id,P]:prev){
  VS cur(P.begin(),P.end());set<V>out;long long full=0,joins=0;
  for(int y=0;y<8;y++)pop[y]=accumulate(cur[0].begin()+m*y,cur[0].begin()+m*(y+1),0);
  map<V,vector<int>> index;vector<VS> margins;for(int i=0;i<(int)cur.size();i++){VS a;for(int j=0;j<k-1;j++)a.push_back(margin(cur[i],k-1,j));margins.push_back(a);index[a.back()].push_back(i);}
  for(int i=0;i<(int)cur.size();i++){
   const V&h=cur[i];vector<int>cand[3];for(int j=0;j<k-1;j++)cand[j]=index[margins[i][j]];int chosen[3];
   function<void(int)> join=[&](int j){
    if(j<k-1){for(int z:cand[j]){bool ok=true;for(int a=0;a<j;a++)if(margins[z][a]!=margins[chosen[a]][j-1])ok=false;if(ok){chosen[j]=z;join(j+1);}}return;}
    joins++;vector<V> opts[8];
    for(int y=0;y<8;y++){
     // Direct integer split of one old half along each marginal edge.
     for(int root=0;root<=h[y*m];root++){V x(m,-1);x[0]=root;bool ok=true;
      for(int a=0;a<m;a++){if(x[a]<0){ok=false;break;}if(x[a]>h[y*m+a]){ok=false;break;}
       for(int b=0;b<k-1;b++){int z=a^(1<<b),s=cur[chosen[b]][y*m+comp(a,b)];int t=s-x[a];if(t<0||t>h[y*m+z]){ok=false;break;}if(x[z]>=0&&x[z]!=t){ok=false;break;}x[z]=t;}if(!ok)break;
      }
      if(ok){V n(2*m);for(int a=0;a<m;a++)n[a]=x[a],n[a+m]=h[y*m+a]-x[a];opts[y].push_back(n);}
     }if(opts[y].empty())return;
    }
    V n(16*m);int W[8]={};vector<int>values[8];int minv[9][8]={},maxv[9][8]={};
    for(int y=7;y>=0;y--){for(auto&a:opts[y]){int g=0;for(int q=0;q<2*m;q++)g+=(y?2:1)*a[q]*(1-2*(__builtin_popcount(q)&1));values[y].push_back(g);}
     int lo=*min_element(values[y].begin(),values[y].end()),hi=*max_element(values[y].begin(),values[y].end());for(int u=0;u<8;u++){int sign=1-2*(__builtin_popcount(u&y)&1);minv[y][u]=minv[y+1][u]+min(sign*lo,sign*hi);maxv[y][u]=maxv[y+1][u]+max(sign*lo,sign*hi);}
    }
    function<void(int)> rec=[&](int y){if(y==8){full++;if(verify(n,k))out.insert(n);return;}for(int i=0;i<(int)opts[y].size();i++){int g=values[y][i];bool ok=true;for(int u=0;u<8;u++){W[u]+=(__builtin_popcount(u&y)&1)?-g:g;if(W[u]+minv[y+1][u]>16||W[u]+maxv[y+1][u]<-16)ok=false;}if(ok){copy(opts[y][i].begin(),opts[y][i].end(),n.begin()+2*m*y);rec(y+1);}for(int u=0;u<8;u++)W[u]-=(__builtin_popcount(u&y)&1)?-g:g;}};
    rec(0);
   };join(0);
  }
  assert(out==target[id]);cout<<"PASS "<<k<<" id "<<id<<" joins "<<joins<<" full "<<full<<" profiles "<<out.size()<<endl;
 }
}
