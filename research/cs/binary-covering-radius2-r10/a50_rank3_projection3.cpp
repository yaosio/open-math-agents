#include<bits/stdc++.h>
using namespace std;using V=vector<int>;using VS=vector<V>;int k,m,L;int pop[8],sg[16][16];vector<int> rem;long long raw,can,pass;
int maxLine(int a,int b,int c,int L){
 int p=a/2+b/2+c/2,r=(a&1)+(b&1)+(c&1);if(p>=L)return 4*L;
 int bins=L-p;if(bins>=r)return 4*p+2*r;
 if(bins==1)return 4*p+(r==2?3:4);
 assert(bins==2&&r==3);return 4*p+5;
}
bool verify(const V& n,int k){
 int m=1<<k,L=16/m;
 // all Walsh characters of projected H and Y, annihilating image U
 for(int q=1;q<m;q++){
  int w[8]={};for(int y=0;y<8;y++)for(int x=0;x<m;x++)w[y]+=(y?2:1)*n[y*m+x]*sg[q][x];
  for(int u=0;u<8;u++){int a=0;for(int y=0;y<8;y++)a+=sg[u][y]*w[y];if(abs(a)>16)return false;}
 }
 auto conv=[&](int a,int b,int q){int z=0;for(int x=0;x<m;x++)z+=n[a*m+x]*n[b*m+(x^q)];return z;};
 for(int h=0;h<m;h++){
  int total=0;
  for(int y=0;y<8;y++){int c=conv(y,y,h);if(!h)c-=pop[y];total+=(y?2:1)*c;}
  if(total/2+(h?0:count_if(pop+1,pop+8,[](int x){return x>0;}))<8*L-(h==0))return false;
  for(int z=1;z<8;z++){
   int c[3],j=0;for(int a=1;a<8;a++){int b=a^z;if(a<b)c[j++]=conv(a,b,h);}assert(j==3);
   int e=conv(0,z,h);
   if(maxLine(c[0],c[1],c[2],L)+e<4*L)return false;
  }
 }
 return true;
}
bool canon1(const V&n){for(int u=0;u<8;u++)for(int b=0;b<2;b++){for(int y=0;y<8;y++){int i=(sg[u][y]<0)^b;if(n[2*y+i]<n[2*y])return false;if(n[2*y+i]>n[2*y])break;}}return true;}
V margin(const V&n,int k,int j){int m=1<<k,h=m/2;V out(8*h);for(int y=0;y<8;y++)for(int a=0;a<m;a++){int b=(a&((1<<j)-1))|((a>>(j+1))<<j);out[y*h+b]+=n[y*m+a];}return out;}
int main(){
 for(int i=0;i<16;i++)for(int j=0;j<16;j++)sg[i][j]=1-2*(__builtin_popcount(i&j)&1);
 int id;string tag;map<int,VS> all;while(cin>>tag>>id){assert(tag=="PROFILE");V n(32);for(int&x:n)cin>>x;all[id].push_back(n);}
 for(auto &[id,cur]:all){
  for(int y=0;y<8;y++)pop[y]=accumulate(cur[0].begin()+4*y,cur[0].begin()+4*y+4,0);
  map<V,map<V,vector<int>>> idx;vector<pair<V,V>> marg;
  for(int i=0;i<(int)cur.size();i++){V a=margin(cur[i],2,1),b=margin(cur[i],2,0);marg.emplace_back(a,b);idx[a][b].push_back(i);}
  long long joins=0,layerpass=0,nodes=0,full=0;set<V>out;
  for(int i=0;i<(int)cur.size();i++){
   auto &[x,y]=marg[i];if(x>y)continue;
   for(auto &[z,list1]:idx[x]){if(z<y)continue;auto it=idx[y].find(z);if(it==idx[y].end())continue;
    for(int j:list1)for(int k:it->second){joins++;const V&p=cur[i],&q=cur[j],&r=cur[k];vector<V> opts[8];bool ok=true;
     for(int a=0;a<8;a++){
      int h[4];for(int z=0;z<4;z++)h[z]=p[a*4+z];
      // new tag=0 half, adjacent-sum equations in each old coordinate
      for(int x=0;x<=h[0];x++){int u[4];u[0]=x;u[1]=r[a*4]-x;u[2]=q[a*4]-x;u[3]=r[a*4+1]-u[2];if(u[1]+u[3]!=q[a*4+1])continue;bool b=true;for(int t=0;t<4;t++)if(u[t]<0||u[t]>h[t])b=false;if(!b)continue;
       V n(8);for(int t=0;t<4;t++)n[t]=u[t],n[t+4]=h[t]-u[t];opts[a].push_back(n);
      }if(opts[a].empty()){ok=false;break;}
     }if(!ok)continue;layerpass++;
     int ord[8],lo[8],hi[8],remlo[9][8]={},remhi[9][8]={};vector<int>vals[8];
     for(int a=0;a<8;a++){ord[a]=a;lo[a]=100;hi[a]=-100;for(auto &n:opts[a]){int w=0;for(int t=0;t<8;t++)w+=(a?2:1)*n[t]*sg[7][t];vals[a].push_back(w);lo[a]=min(lo[a],w);hi[a]=max(hi[a],w);}}
     sort(ord,ord+8,[&](int a,int b){return opts[a].size()<opts[b].size();});
     for(int d=7;d>=0;d--){int a=ord[d];for(int u=0;u<8;u++){int e=sg[u][a];remlo[d][u]=remlo[d+1][u]+min(e*lo[a],e*hi[a]);remhi[d][u]=remhi[d+1][u]+max(e*lo[a],e*hi[a]);}}
     V n(64);int sum[8]={};
     function<void(int)>rec=[&](int d){nodes++;if(d==8){full++;if(verify(n,3)){
       int pos[3]={0,1,2};do{V w(64);for(int y=0;y<8;y++)for(int a=0;a<8;a++){int b=0;for(int j=0;j<3;j++)b|=((a>>j)&1)<<pos[j];w[y*8+b]=n[y*8+a];}out.insert(w);}while(next_permutation(pos,pos+3));}return;}
      int a=ord[d];for(int o=0;o<(int)opts[a].size();o++){int v=vals[a][o];bool ok=true;for(int u=0;u<8;u++){sum[u]+=sg[u][a]*v;if(sum[u]+remlo[d+1][u]>16||sum[u]+remhi[d+1][u]<-16)ok=false;}if(ok){copy(opts[a][o].begin(),opts[a][o].end(),n.begin()+8*a);rec(d+1);}for(int u=0;u<8;u++)sum[u]-=sg[u][a]*v;}
     };rec(0);
    }
   }
  }
  cerr<<"id "<<id<<" parent "<<cur.size()<<" joins "<<joins<<" layerpass "<<layerpass<<" nodes "<<nodes<<" full "<<full<<" pass "<<out.size()<<endl;
  for(auto&n:out){cout<<"PROFILE "<<id;for(int x:n)cout<<" "<<x;cout<<'\n';}
 }
}
