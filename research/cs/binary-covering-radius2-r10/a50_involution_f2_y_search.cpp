#include<bits/stdc++.h>
using namespace std;
int Y[24],C[128],W[128],pop[128],cur,r,M,ymask,F1,fixedSame,tabu[24][128];vector<int>allowed;
int deficit(int d){int need=1<<r;int n=(d&ymask)?4*C[d]+2*(pop[d]+pop[d^F1]):2*C[d]+(d==F1&&F1!=0);return max(0,need-n);}
int score(){int s=0;for(int d=1;d<M;d++)s+=(deficit(d)+1)/2;int supp=0;bool seen[32]={};for(int y=1;y<M;y++)if(pop[y]&&!seen[y&ymask]){seen[y&ymask]=true;supp++;}s+=max(0,ymask-supp-2*C[0]-(fixedSame&&!seen[1]));for(int u=1;u<M;u++)s+=max(0,abs(2*W[u]+1+(__builtin_parity(u&F1)?-1:1))-18)/2;return s;}
void init(){memset(C,0,sizeof(C));memset(W,0,sizeof(W));memset(pop,0,sizeof(pop));for(int y:Y){pop[y]++;for(int u=1;u<M;u++)W[u]+=__builtin_parity(u&y)?-1:1;}for(int i=0;i<24;i++)for(int j=0;j<i;j++)C[Y[i]^Y[j]]++;cur=score();}
int mv(int i,int p,bool commit){int a=Y[i];if(a==p)return cur;for(int j=0;j<24;j++)if(i!=j){C[a^Y[j]]--;C[p^Y[j]]++;}pop[a]--;pop[p]++;for(int u=1;u<M;u++)if(__builtin_parity(u&(a^p)))W[u]+=__builtin_parity(u&a)?2:-2;int s=score();if(commit){Y[i]=p;cur=s;}else{for(int j=0;j<24;j++)if(i!=j){C[a^Y[j]]++;C[p^Y[j]]--;}pop[a]++;pop[p]--;for(int u=1;u<M;u++)if(__builtin_parity(u&(a^p)))W[u]-=__builtin_parity(u&a)?2:-2;}return s;}
int main(int argc,char**argv){r=atoi(argv[1]);M=1<<(10-r);ymask=(1<<r)-1;F1=atoi(argv[2]);fixedSame=(F1==0);for(int i=1;i<M;i++)if(i&ymask)allowed.push_back(i);int trials=atoi(argv[3]),steps=atoi(argv[4]);mt19937 rng(20261227+F1+r);int found=0;set<array<int,24>>seen;int global=999;
 for(int t=0;t<trials;t++){
  if(t%3==0){auto S=allowed;shuffle(S.begin(),S.end(),rng);for(int i=0;i<24;i++)Y[i]=S[i];}
  else{for(int&i:Y)i=allowed[rng()%allowed.size()];}
  init();memset(tabu,0,sizeof(tabu));int best=cur,bestY[24],last=0;copy(Y,Y+24,bestY);
  for(int k=1;k<=steps;k++){
   if(cur<global){global=cur;cerr<<"global "<<global<<" trial "<<t<<" step "<<k<<endl;}
   if(cur<best){best=cur;copy(Y,Y+24,bestY);last=k;}
   if(cur==0){array<int,24>A;copy(Y,Y+24,A.begin());sort(A.begin(),A.end());if(seen.insert(A).second){found++;for(int y:A)cout<<y<<" 0 ";cout<<endl;}break;}
   if(k-last>120){copy(bestY,bestY+24,Y);init();for(int j=0;j<3;j++)mv(rng()%24,allowed[rng()%allowed.size()],true);memset(tabu,0,sizeof(tabu));last=k;}
   int d=0,num=0;for(int x=1;x<M;x++)if(deficit(x)&&rng()%++num==0)d=x;
   int bv=999,bi=-1,bp=-1,eq=0;
   for(int j=0;j<24;j++){int i=rng()%24,p;if(d&&rng()%5){int a=rng()%26;p=d^(a<24?Y[a]:a==24?0:F1);if(!(p&ymask))continue;}else p=allowed[rng()%allowed.size()];if(p==Y[i])continue;int s=mv(i,p,false);if(tabu[i][p]>k&&s>=best)continue;if(s<bv){bv=s;bi=i;bp=p;eq=1;}else if(s==bv&&rng()%++eq==0){bi=i;bp=p;}}
   if(bi<0){bi=rng()%24;bp=allowed[rng()%allowed.size()];}int a=Y[bi];mv(bi,bp,true);tabu[bi][a]=k+3+rng()%6;
  }
 }
 cerr<<"trials "<<trials<<" covers "<<found<<" best "<<global<<endl;
}
