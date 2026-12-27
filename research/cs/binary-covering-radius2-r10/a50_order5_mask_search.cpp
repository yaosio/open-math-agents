#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int mul(int a,int b){int x=0;while(b){if(b&1)x^=a;b>>=1;a<<=1;if(a&16)a^=19;}return x;}
int tr(int x){return mul(x&15,8)|(mul(x>>4&15,8)<<4);}
vector<vector<int>>orb;int id[256];U self[51],pairc[51][51];
int diff[16][16];int V[10],L[10],n;
struct Coverage {U m[4];};
Coverage eval(int except=-1,int p=-1){
 Coverage c{};for(int i=0;i<n;i++){int v=i==except?p:V[i];for(int d=0;d<4;d++)if(diff[L[i]][L[i]]>>d&1)c.m[d]|=self[v];
  for(int j=0;j<i;j++){int w=j==except?p:V[j];for(int d=0;d<4;d++)if(diff[L[i]][L[j]]>>d&1)c.m[d]|=pairc[v][w];}}
 return c;
}
int count(Coverage c){int s=0;for(U x:c.m)s+=__builtin_popcountll(x);return s;}
void init(){fill(id,id+256,-1);for(int x=1;x<256;x++)if(id[x]<0){vector<int>B;int y=x;do{B.push_back(y);id[y]=orb.size();y=tr(y);}while(y!=x);orb.push_back(B);}assert(orb.size()==51);
 for(int i=0;i<51;i++){for(int a:orb[i])for(int b:orb[i])if(a!=b)self[i]|=1ULL<<id[a^b];for(int j=0;j<i;j++){for(int a:orb[i])for(int b:orb[j])pairc[i][j]|=1ULL<<id[a^b];pairc[j][i]=pairc[i][j];}}
 for(int a=1;a<16;a++)for(int b=1;b<16;b++)for(int i=0;i<4;i++)for(int j=0;j<4;j++)if((a>>i&1)&&(b>>j&1))diff[a][b]|=1<<(i^j);
}
int main(int argc,char**argv){init();int trials=atoi(argv[1]),steps=atoi(argv[2]);mt19937 rng(atoi(argv[3]));int global=0,idp=0;
 while(cin>>n){for(int i=0;i<n;i++)cin>>L[i];int bestp=0;
 for(int trl=0;trl<trials;trl++){bool used[51]={};int tabu[51]={};for(int i=0;i<n;i++){do V[i]=rng()%51;while(used[V[i]]);used[V[i]]=true;}
 int best=0,bestV[10],last=0;
 for(int t=1;t<=steps;t++){
 int score=count(eval());if(score>best){best=score;copy(V,V+n,bestV);last=t;}if(score>global){global=score;cerr<<"best "<<global<<" missing "<<(204-global)*5<<" pattern "<<idp<<" trial "<<trl<<" step "<<t<<endl;}
 if(score==204){cout<<"WITNESS ";for(int i=0;i<n;i++)for(int d=0;d<4;d++)if(L[i]>>d&1)for(int v:orb[V[i]])cout<<(d*256+v)<<" ";cout<<endl;return 0;}
 if(t-last>100){fill(used,used+51,false);copy(bestV,bestV+n,V);for(int i=0;i<n;i++)used[V[i]]=true;for(int j=0;j<2;j++){int i=rng()%n,p;do p=rng()%51;while(used[p]);used[V[i]]=false;used[p]=true;V[i]=p;}fill(tabu,tabu+51,0);last=t;continue;}
 int bi=-1,bp=-1,bs=-1,eq=0;
 for(int i=0;i<n;i++){
 Coverage base{};for(int j=0;j<n;j++)if(j!=i){for(int d=0;d<4;d++)if(diff[L[j]][L[j]]>>d&1)base.m[d]|=self[V[j]];
  for(int k=0;k<j;k++)if(k!=i)for(int d=0;d<4;d++)if(diff[L[j]][L[k]]>>d&1)base.m[d]|=pairc[V[j]][V[k]];}
 for(int p=0;p<51;p++)if(!used[p]){
 Coverage c=base;for(int d=0;d<4;d++)if(diff[L[i]][L[i]]>>d&1)c.m[d]|=self[p];
 for(int j=0;j<n;j++)if(j!=i)for(int d=0;d<4;d++)if(diff[L[i]][L[j]]>>d&1)c.m[d]|=pairc[p][V[j]];
 int s=count(c);if(tabu[p]>t&&s<=best)continue;if(s>bs){bs=s;bi=i;bp=p;eq=1;}else if(s==bs&&rng()%++eq==0){bi=i;bp=p;}
 }}
 if(bi<0)break;tabu[V[bi]]=t+3+rng()%8;used[V[bi]]=false;used[bp]=true;V[bi]=bp;
 }
 bestp=max(bestp,best);cout<<"RESULT "<<idp<<" trial "<<trl<<" score "<<best<<" ";for(int i=0;i<n;i++)cout<<L[i]<<":"<<bestV[i]<<",";cout<<endl;
 }cerr<<"pattern "<<idp++<<" best "<<bestp<<endl;
 }
}
