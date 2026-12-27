#include<bits/stdc++.h>
using namespace std;using V=vector<int>;using VS=vector<V>;
int pop[6],id,sg[64][64];
bool verify(const V&n,int k){
 int m=1<<k,L=64/m;
 for(int h=0;h<m;h++){
  int c[6][6]={};for(int i=0;i<6;i++)for(int j=i;j<6;j++){for(int a=0;a<m;a++)c[i][j]+=n[i*m+a]*n[j*m+(a^h)];c[j][i]=c[i][j];}
  int s=0;for(int i=0;i<6;i++)s+=(c[i][i]-(h?0:pop[i]))/2;if(s<L-(h==0))return false;
  for(int i=1;i<6;i++){int q=c[0][i]+(c[i][i]-(h?0:pop[i]))/2+(!h&&pop[i]>0);for(int j=1;j<6;j++)if(j!=i)for(int l=j+1;l<6;l++)if(l!=i)q+=c[j][l];if(q<L)return false;}
 }
 for(int u=1;u<m;u++){
  int g[6]={};for(int i=0;i<6;i++)for(int a=0;a<m;a++)g[i]+=n[i*m+a]*sg[u][a];int s=accumulate(g+1,g+6,0);
  if(abs(g[0]+3*s)>16)return false;for(int i=1;i<6;i++)if(abs(g[0]-s+4*g[i])>16)return false;
 }
 return true;
}
V margin(const V&n,int k,int j){int m=1<<k,h=m/2;V out(6*h);for(int y=0;y<6;y++)for(int a=0;a<m;a++){int b=(a&((1<<j)-1))|((a>>(j+1))<<j);out[y*h+b]+=n[y*m+a];}return out;}
int comp(int a,int b){return (a&((1<<b)-1))|((a>>(b+1))<<b);}
int main(int argc,char**argv){
 for(int a=0;a<64;a++)for(int b=0;b<64;b++)sg[a][b]=1-2*(__builtin_popcount(a&b)&1);
 int k=atoi(argv[1]);if(k==1){
  vector<V>profiles={{14,2,2,2,3,3},{11,1,2,2,4,4},{11,1,2,3,3,4},{11,1,3,3,3,3},{11,2,2,2,3,4},{11,2,2,3,3,3}};
  id=0;for(auto&p:profiles){copy(p.begin(),p.end(),pop);V n(12);int raw=0,pass=0;function<void(int,bool)>rec=[&](int d,bool fixed){if(d==6){raw++;if(verify(n,1)){pass++;cout<<"PROFILE "<<id;for(int x:n)cout<<" "<<x;cout<<'\n';}return;}for(int a=0;a<=pop[d];a++){if(!fixed&&a*2<pop[d])continue;n[2*d]=a;n[2*d+1]=pop[d]-a;rec(d+1,fixed||a*2!=pop[d]);}};rec(0,false);cerr<<"id "<<id++<<" raw "<<raw<<" pass "<<pass<<endl;}return 0;
 }
 string tag;map<int,VS> all;int m=1<<(k-1);
 while(cin>>tag>>id){assert(tag=="PROFILE");V n(6*m);for(int&x:n)cin>>x;all[id].push_back(n);}
 for(auto &[id,cur]:all){
  for(int y=0;y<6;y++)pop[y]=accumulate(cur[0].begin()+m*y,cur[0].begin()+m*(y+1),0);
  vector<VS> marg;map<V,vector<int>> index;
  for(int i=0;i<(int)cur.size();i++){VS a;for(int j=0;j<k-1;j++)a.push_back(margin(cur[i],k-1,j));marg.push_back(a);index[a.back()].push_back(i);}
  long long joins=0,layerpass=0,full=0;set<V>out;
  for(int i=0;i<(int)cur.size();i++){
   const V&h=cur[i];if(k==3&&marg[i][1]>marg[i][0])continue;vector<int>cand[6];for(int j=0;j<k-1;j++)cand[j]=index[marg[i][j]];int chosen[6];
   function<void(int)> join=[&](int j){
    if(j<k-1){for(int z:cand[j]){if(k==3&&j==0&&marg[z][0]<marg[i][0])continue;bool ok=true;for(int a=0;a<j;a++)if(marg[z][a]!=marg[chosen[a]][j-1])ok=false;if(ok){chosen[j]=z;join(j+1);}}return;}
    joins++;vector<V> opts[6];
    for(int y=0;y<6;y++){
     for(int root=0;root<=h[y*m];root++){V x(m,-1);x[0]=root;bool ok=true;
      for(int a=0;a<m;a++){if(x[a]<0||x[a]>h[y*m+a]){ok=false;break;}for(int b=0;b<k-1;b++){int z=a^(1<<b),s=cur[chosen[b]][y*m+comp(a,b)],t=s-x[a];if(t<0||t>h[y*m+z]||(x[z]>=0&&x[z]!=t)){ok=false;break;}x[z]=t;}if(!ok)break;}
      if(ok){V n(2*m);for(int a=0;a<m;a++)n[a]=x[a],n[a+m]=h[y*m+a]-x[a];opts[y].push_back(n);}
     }if(opts[y].empty())return;
    }
    layerpass++;V n(12*m);function<void(int)>rec=[&](int y){if(y==6){full++;if(verify(n,k)){if(k==3){int pos[]={0,1,2};do{V r(n.size());for(int y=0;y<6;y++)for(int a=0;a<8;a++){int b=0;for(int j=0;j<3;j++)b|=((a>>j)&1)<<pos[j];r[y*8+b]=n[y*8+a];}out.insert(move(r));}while(next_permutation(pos,pos+3));}else out.insert(n);}return;}for(auto&z:opts[y]){copy(z.begin(),z.end(),n.begin()+2*m*y);rec(y+1);}};rec(0);
   };join(0);
  }
  cerr<<"k "<<k<<" id "<<id<<" parent "<<cur.size()<<" joins "<<joins<<" layerpass "<<layerpass<<" full "<<full<<" pass "<<out.size()<<endl;
  for(auto&n:out){cout<<"PROFILE "<<id;for(int x:n)cout<<" "<<x;cout<<'\n';}
 }
}
