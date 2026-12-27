#include <bits/stdc++.h>
using namespace std;int Q[18],n[18],h[18],vert[18],ct[32][4],loss[32],slack[32],nv,score;vector<pair<int,int>> pairs[32];mt19937 rng(73);
void addct(int g,int t,int w){score-=max(0,8-ct[g][t]);ct[g][t]+=w;score+=max(0,8-ct[g][t]);}
void pairupdate(int i,int j,int sign){int g=Q[i]^Q[j],a=h[i]^h[j];bool v=vert[i]||n[i]==2,u=vert[j]||n[j]==2;
 if(v&&u)addct(g,a,sign*n[i]*n[j]);else if(v||u){for(int x=1;x<4;x++)addct(g,a^x,sign*(v?n[i]:n[j]));}else{for(int x=0;x<4;x++)addct(g,a^x,sign*(x==0?3:2));}}
bool allowed(int i,int v){if(n[i]==2)return !v;if(v==vert[i])return true;if(v){if(nv>=6)return false;for(int j=0;j<18;j++)if(i!=j&&vert[j]&&loss[Q[i]^Q[j]]+5>slack[Q[i]^Q[j]])return false;}else if(nv<=1)return false;return true;}
void change(int i,int t,int v){for(int j=0;j<18;j++)if(i!=j)pairupdate(i,j,-1);if(v!=vert[i]){for(int j=0;j<18;j++)if(i!=j&&vert[j])loss[Q[i]^Q[j]]+=5*(v-vert[i]);nv+=v-vert[i];vert[i]=v;}h[i]=t;for(int j=0;j<18;j++)if(i!=j)pairupdate(i,j,1);}
void init(){memset(ct,0,sizeof ct);fill(vert,vert+18,0);fill(loss,loss+32,0);nv=0;score=31*4*8;for(int i=0;i<18;i++)h[i]=rng()%4;int z;do{z=rng()%18;}while(n[z]==2);vert[z]=1;nv=1;for(int i=0;i<18;i++)for(int j=0;j<i;j++)pairupdate(i,j,1);}
int main(int argc,char**argv){int r=atoi(argv[1]),iters=atoi(argv[2]);rng.seed(atoi(argv[3]));for(int z=0;z<=r;z++){for(int&i:Q)cin>>i;fill(n,n+18,3);for(int j=0;j<4;j++){int x;cin>>x;n[find(Q,Q+18,x)-Q]=2;}}for(int i=0;i<18;i++)for(int j=0;j<i;j++){int g=Q[i]^Q[j];pairs[g].push_back({i,j});slack[g]+=n[i]*n[j];}for(int g=1;g<32;g++)slack[g]-=32;
 int best=1024,solH[18],solV[18];auto time=chrono::steady_clock::now();
 for(int it=0;it<iters;it++){
  if(it%20000==0)init();if(!score){cout<<"FOUND ";for(int i=0;i<18;i++)cout<<Q[i]<<":"<<h[i]<<":"<<vert[i]<<" ";cout<<endl;return 0;}
  int g,t;do{g=1+rng()%31;t=rng()%4;}while(ct[g][t]>=8);
  auto e=pairs[g][rng()%pairs[g].size()];int i=e.first,j=e.second;if(rng()%2)swap(i,j);
  int st=score,oldh=h[i],oldv=vert[i],bv=-1,bh=-1,bs=INT_MAX;
  for(int v=0;v<=1;v++)if(allowed(i,v))for(int hh=0;hh<4;hh++)if(hh!=oldh||v!=oldv){change(i,hh,v);if(score<bs||(score==bs&&rng()%2)){bs=score;bh=hh;bv=v;}change(i,oldh,oldv);}
  double temp=0.05+2.5*(1.-double(it%20000)/20000);
  if(bs<=st||generate_canonical<double,32>(rng)<exp((st-bs)/temp))change(i,bh,bv);
  if(score<best){best=score;copy(h,h+18,solH);copy(vert,vert+18,solV);cerr<<"best "<<best<<" it "<<it<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-time).count()<<endl;}
 }
 cout<<"BEST "<<best<<" ";for(int i=0;i<18;i++)cout<<Q[i]<<":"<<solH[i]<<":"<<solV[i]<<" ";cout<<endl;cerr<<"done "<<best<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-time).count()<<endl;
}
