#include <bits/stdc++.h>
using namespace std;int Q[18],n[18],p[18][3],qidx[32];bool edge[18][18];uint32_t dirs[18];int c[1024],slack[32],weight[32];int hole=0,score=0;vector<pair<int,int>> pairs[32];mt19937 rng(42);
uint32_t dmask(int i,int k=-1,int z=-1){uint32_t m=0;for(int a=0;a<n[i];a++)for(int b=0;b<a;b++){int u=a==k?z:p[i][a],v=b==k?z:p[i][b];m|=1u<<(u^v);}return m;}
bool compatible(int i,uint32_t d){for(int j=0;j<18;j++)if(edge[i][j]&&(dirs[j]&d))return false;return true;}
void upd(int g,int d){int was=c[g];c[g]+=d;if(!was&&c[g]){--hole;score-=weight[g>>5];}if(was&&!c[g]){++hole;score+=weight[g>>5];}}
void init(){fill(c,c+1024,0);c[0]=1;hole=1023;score=0;for(int g=1;g<1024;g++)score+=weight[g>>5];fill(dirs,dirs+18,0);vector<int>ord(18);iota(ord.begin(),ord.end(),0);shuffle(ord.begin(),ord.end(),rng);
 for(int i:ord){uint32_t m;do{p[i][0]=rng()%32;do{p[i][1]=rng()%32;}while(p[i][1]==p[i][0]);if(n[i]==3){do{p[i][2]=rng()%32;}while(p[i][2]==p[i][0]||p[i][2]==p[i][1]);}m=dmask(i);}while(!compatible(i,m));dirs[i]=m;}
 vector<int>S;for(int i=0;i<18;i++)for(int k=0;k<n[i];k++)S.push_back(Q[i]*32+p[i][k]);assert(S.size()==50);for(int i=0;i<50;i++)for(int j=0;j<i;j++)upd(S[i]^S[j],1);
}
void movePoint(int i,int k,int z){int x=Q[i]*32+p[i][k],y=Q[i]*32+z;for(int j=0;j<18;j++)for(int l=0;l<n[j];l++)if(j!=i||l!=k){int w=Q[j]*32+p[j][l];upd(x^w,-1);upd(y^w,1);}p[i][k]=z;dirs[i]=dmask(i);}
int main(int argc,char**argv){int r=atoi(argv[1]),iters=atoi(argv[2]),strict=atoi(argv[3]),wgt=atoi(argv[4]);rng.seed(atoi(argv[5]));for(int z=0;z<=r;z++){for(int&i:Q)cin>>i;fill(n,n+18,3);for(int j=0;j<4;j++){int x;cin>>x;int i=find(Q,Q+18,x)-Q;assert(i<18);n[i]=2;}}for(int i=0;i<18;i++)for(int j=0;j<i;j++){int g=Q[i]^Q[j];pairs[g].push_back({i,j});slack[g]+=n[i]*n[j];}for(int g=1;g<32;g++){slack[g]-=32;assert(slack[g]>=0);if(strict&&slack[g]<2)for(auto [i,j]:pairs[g])edge[i][j]=edge[j][i]=true;weight[g]=wgt&&slack[g]<2?2:1;}weight[0]=1;
 int best=1024;auto t=chrono::steady_clock::now();long long eval=0,prune=0;vector<int>good;
 for(int it=0;it<iters;it++){
  if(it%300000==0)init();if(!hole){cout<<"FOUND ";for(int i=0;i<18;i++)for(int k=0;k<n[i];k++)cout<<Q[i]*32+p[i][k]<<" ";cout<<endl;return 0;}
  int g;do{g=rng()%1024;}while(c[g]);int a,b,z;
  if(g>>5){auto e=pairs[g>>5][rng()%pairs[g>>5].size()];a=e.first;b=e.second;if(rng()%2)swap(a,b);z=(g&31)^p[b][rng()%n[b]];}else{a=rng()%18;b=a;z=g^p[a][rng()%n[a]];}
  bool present=false;for(int k=0;k<n[a];k++)present|=p[a][k]==z;if(present)continue;
  int oldscore=score,bestscore=INT_MAX,bestk=-1;
  for(int k=0;k<n[a];k++){uint32_t d=dmask(a,k,z);if(strict&&!compatible(a,d)){++prune;continue;}int old=p[a][k];movePoint(a,k,z);++eval;if(score<bestscore){bestscore=score;bestk=k;}movePoint(a,k,old);}
  if(bestk<0)continue;
  double temp=0.12+3.0*(1.-double(it%300000)/300000);
  if(bestscore<=oldscore||generate_canonical<double,32>(rng)<exp((oldscore-bestscore)/temp))movePoint(a,bestk,z);
  if(hole<best){best=hole;good.clear();for(int i=0;i<18;i++)for(int k=0;k<n[i];k++)good.push_back(Q[i]*32+p[i][k]);cerr<<"best "<<best<<" it "<<it<<" eval "<<eval<<" prune "<<prune<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
 }
 cout<<"BEST ";for(int x:good)cout<<x<<" ";cout<<endl;cerr<<"done "<<best<<" eval "<<eval<<" prune "<<prune<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
