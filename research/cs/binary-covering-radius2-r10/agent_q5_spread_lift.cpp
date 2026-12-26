#include <bits/stdc++.h>
using namespace std;int Q[18],n[18],p[18][3],co[18],off[18],cnum[9],U[9][3],lowdir[18],slack[32],loss[32],weight[32];int cv[1024],hole,score;vector<pair<int,int>> pairs[32];mt19937 rng(42);int mul(int a,int b){int s=0;while(b){if(b&1)s^=a;b>>=1;a<<=1;if(a&8)a^=11;}return s;}
inline void points(int i,int t,int k,int*P){if(n[i]==3){for(int j=0;j<3;j++)P[j]=t^U[k][j];}else{P[0]=t;P[1]=t^lowdir[i];}}
void upd(int g,int d){int was=cv[g];cv[g]+=d;if(!was&&cv[g]){--hole;score-=weight[g>>5];}if(was&&!cv[g]){++hole;score+=weight[g>>5];}}
bool allowed(int i,int k){if(n[i]!=3||k==co[i])return true;if(cnum[co[i]]<=1)return false;for(int j=0;j<18;j++)if(i!=j&&n[j]==3&&co[j]==k&&loss[Q[i]^Q[j]]+5>slack[Q[i]^Q[j]])return false;return true;}
void moveFiber(int i,int t,int k){int P[3];points(i,t,k,P);for(int a=0;a<n[i];a++)for(int b=0;b<a;b++){upd(p[i][a]^p[i][b],-1);upd(P[a]^P[b],1);}for(int j=0;j<18;j++)if(i!=j)for(int a=0;a<n[i];a++)for(int b=0;b<n[j];b++){int q=(Q[i]^Q[j])*32;upd(q|(p[i][a]^p[j][b]),-1);upd(q|(P[a]^p[j][b]),1);}
 if(n[i]==3&&k!=co[i]){for(int j=0;j<18;j++)if(i!=j&&n[j]==3){if(co[j]==co[i])loss[Q[i]^Q[j]]-=5;if(co[j]==k)loss[Q[i]^Q[j]]+=5;}--cnum[co[i]];++cnum[k];co[i]=k;}off[i]=t;copy(P,P+n[i],p[i]);}
void init(){fill(cv,cv+1024,0);cv[0]=1;hole=1023;score=0;for(int g=1;g<1024;g++)score+=weight[g>>5];vector<int> H,L;for(int i=0;i<18;i++)(n[i]==3?H:L).push_back(i);int ds[4]={16,20,24,28};shuffle(ds,ds+4,rng);for(int j=0;j<4;j++)lowdir[L[j]]=ds[j];
 bool ok=false;while(!ok){fill(cnum,cnum+9,0);fill(loss,loss+32,0);shuffle(H.begin(),H.end(),rng);vector<int> C={0,1,2,3,4,5,6,7,8};while(C.size()<14)C.push_back(rng()%9);shuffle(C.begin(),C.end(),rng);
 for(int j=0;j<14;j++){co[H[j]]=C[j];cnum[C[j]]++;}
 ok=true;for(int i:H)for(int j:H)if(i<j&&co[i]==co[j]){int g=Q[i]^Q[j];loss[g]+=5;if(loss[g]>slack[g])ok=false;}
 }
 vector<int>S;for(int i=0;i<18;i++){if(n[i]==2)co[i]=-1;off[i]=rng()%32;points(i,off[i],co[i],p[i]);for(int k=0;k<n[i];k++)S.push_back(Q[i]*32+p[i][k]);}assert(S.size()==50);for(int i=0;i<50;i++)for(int j=0;j<i;j++)upd(S[i]^S[j],1);for(int g=1;g<32;g++)assert(cv[g]>0);
}
int main(int argc,char**argv){int r=atoi(argv[1]),iters=atoi(argv[2]),mode=atoi(argv[3]);rng.seed(atoi(argv[4]));for(int z=0;z<=r;z++){for(int&i:Q)cin>>i;fill(n,n+18,3);for(int j=0;j<4;j++){int x;cin>>x;n[find(Q,Q+18,x)-Q]=2;}}for(int a=0;a<8;a++)for(int h=1;h<=3;h++)U[a][h-1]=h|(mul(a,h)<<2);U[8][0]=4;U[8][1]=8;U[8][2]=12;for(int i=0;i<18;i++)for(int j=0;j<i;j++){int g=Q[i]^Q[j];pairs[g].push_back({i,j});slack[g]+=n[i]*n[j];}for(int g=1;g<32;g++){slack[g]-=32;assert(slack[g]>=0);weight[g]=mode&&slack[g]<3?2:1;}weight[0]=1;
 int best=1024;vector<int>good;auto time=chrono::steady_clock::now();long long prune=0,eval=0;
 for(int it=0;it<iters;it++){
  if(it%100000==0)init();if(!hole){cout<<"FOUND ";for(int i=0;i<18;i++)for(int k=0;k<n[i];k++)cout<<Q[i]*32+p[i][k]<<" ";cout<<endl;return 0;}
  int g;do{g=rng()%1024;}while(cv[g]);assert(g>>5);auto e=pairs[g>>5][rng()%pairs[g>>5].size()];int a=e.first,b=e.second;if(rng()%2)swap(a,b);
  int k=co[a];if(n[a]==3&&rng()%3==0)k=rng()%9;if(!allowed(a,k)){++prune;continue;}int tar=(g&31)^p[b][rng()%n[b]];int z=tar^(n[a]==3?U[k][rng()%3]:(rng()%2?lowdir[a]:0));int oldt=off[a],oldk=co[a],olds=score;moveFiber(a,z,k);++eval;
  double temp=0.1+4.0*(1.-double(it%100000)/100000);
  if(score>olds&&generate_canonical<double,32>(rng)>=exp((olds-score)/temp))moveFiber(a,oldt,oldk);
  if(hole<best){best=hole;good.clear();for(int i=0;i<18;i++)for(int j=0;j<n[i];j++)good.push_back(Q[i]*32+p[i][j]);cerr<<"best "<<best<<" it "<<it<<" eval "<<eval<<" prune "<<prune<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-time).count()<<endl;}
 }
 cout<<"BEST ";for(int x:good)cout<<x<<" ";cout<<endl;cerr<<"done "<<best<<" eval "<<eval<<" prune "<<prune<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-time).count()<<endl;
}
