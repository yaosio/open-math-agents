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
int compress(int x,int j){return (x&((1<<j)-1))|((x>>(j+1))<<j);}
int main(){
 for(int i=0;i<16;i++)for(int j=0;j<16;j++)sg[i][j]=1-2*(__builtin_popcount(i&j)&1);
 int id;string tag;map<int,VS> all;while(cin>>tag>>id){assert(tag=="PROFILE");V n(64);for(int&x:n)cin>>x;all[id].push_back(n);}
 for(auto &[id,cur]:all){
  for(int y=0;y<8;y++)pop[y]=accumulate(cur[0].begin()+8*y,cur[0].begin()+8*y+8,0);
  map<V,vector<int>> idx;vector<array<V,3>> marg;for(int i=0;i<(int)cur.size();i++){array<V,3> a;for(int j=0;j<3;j++)a[j]=margin(cur[i],3,j);marg.push_back(a);idx[a[2]].push_back(i);}
  long long joins=0,layerpass=0,nodes=0,full=0;set<V>out;
  for(int i=0;i<(int)cur.size();i++){
   const V &p=cur[i];vector<int> cand[3];for(int j=0;j<3;j++)cand[j]=idx[marg[i][j]];
   for(int j:cand[0])for(int k:cand[1]){
    if(marg[j][0]!=marg[k][0])continue;
    for(int l:cand[2]){
     if(marg[j][1]!=marg[l][0]||marg[k][1]!=marg[l][1])continue;joins++;
     const V* q[]={&cur[j],&cur[k],&cur[l]};vector<V> opts[8];bool good=true;
     for(int y=0;y<8;y++){
      int off[8],sign[8];off[0]=0;sign[0]=1;
      for(int a=1;a<8;a++){int b=__builtin_ctz((unsigned)a),x=a^(1<<b);off[a]=(*q[b])[y*8+compress(x,b)]-off[x];sign[a]=-sign[x];}
      bool consistent=true;for(int a=0;a<8;a++)for(int b=0;b<3;b++)if(!(a>>b&1))if(off[a]+off[a^(1<<b)]!=(*q[b])[y*8+compress(a,b)])consistent=false;
      if(!consistent){good=false;break;}
      for(int x=0;x<=p[y*8];x++){V n(16);bool ok=true;for(int a=0;a<8;a++){int z=off[a]+sign[a]*x;if(z<0||z>p[y*8+a]){ok=false;break;}n[a]=z;n[a+8]=p[y*8+a]-z;}if(ok)opts[y].push_back(n);}
      if(opts[y].empty()){good=false;break;}
     }
     if(!good)continue;layerpass++;
     int ord[8],lo[8],hi[8],remlo[9][8]={},remhi[9][8]={};vector<int>vals[8];
     for(int a=0;a<8;a++){ord[a]=a;lo[a]=100;hi[a]=-100;for(auto &n:opts[a]){int w=0;for(int t=0;t<16;t++)w+=(a?2:1)*n[t]*sg[15][t];vals[a].push_back(w);lo[a]=min(lo[a],w);hi[a]=max(hi[a],w);}}
     sort(ord,ord+8,[&](int a,int b){return opts[a].size()<opts[b].size();});
     for(int d=7;d>=0;d--){int a=ord[d];for(int u=0;u<8;u++){int e=sg[u][a];remlo[d][u]=remlo[d+1][u]+min(e*lo[a],e*hi[a]);remhi[d][u]=remhi[d+1][u]+max(e*lo[a],e*hi[a]);}}
     V n(128);int sum[8]={};
     function<void(int)>rec=[&](int d){nodes++;if(d==8){full++;if(verify(n,4))out.insert(n);return;}int a=ord[d];for(int o=0;o<(int)opts[a].size();o++){int v=vals[a][o];bool ok=true;for(int u=0;u<8;u++){sum[u]+=sg[u][a]*v;if(sum[u]+remlo[d+1][u]>16||sum[u]+remhi[d+1][u]<-16)ok=false;}if(ok){copy(opts[a][o].begin(),opts[a][o].end(),n.begin()+16*a);rec(d+1);}for(int u=0;u<8;u++)sum[u]-=sg[u][a]*v;}};rec(0);
    }
   }
  }
  cerr<<"id "<<id<<" parent "<<cur.size()<<" joins "<<joins<<" layerpass "<<layerpass<<" nodes "<<nodes<<" full "<<full<<" pass "<<out.size()<<endl;
  for(auto&n:out){cout<<"PROFILE "<<id;for(int x:n)cout<<" "<<x;cout<<'\n';}
 }
}
