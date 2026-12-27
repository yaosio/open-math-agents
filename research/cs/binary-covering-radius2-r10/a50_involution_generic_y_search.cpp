#include<bits/stdc++.h>
using namespace std;
int Y[25],C[128],W[128],pop[128],tabu[25][128],cur,r,M,ymask;vector<int>allowed;
int score(){int s=0;for(int d=1;d<M;d++)s+=max(0,((1<<(r-2+int((d&ymask)==0))))-C[d]);int supp=0;bool seen[32]={};for(int y=1;y<M;y++)if(pop[y]&&!seen[y&ymask]){seen[y&ymask]=true;supp++;}s+=max(0,ymask-supp-2*C[0]);for(int u=1;u<M;u++)s+=max(0,abs(W[u])-9)/2;return s;}
void init(){memset(C,0,sizeof(C));memset(W,0,sizeof(W));memset(pop,0,sizeof(pop));for(int y:Y){pop[y]++;for(int u=1;u<M;u++)W[u]+=__builtin_parity(u&y)?-1:1;}for(int i=0;i<25;i++)for(int j=0;j<i;j++)C[Y[i]^Y[j]]++;cur=score();}
int mv(int i,int p,bool commit){int a=Y[i];if(a==p)return cur;for(int j=0;j<25;j++)if(i!=j){C[a^Y[j]]--;C[p^Y[j]]++;}pop[a]--;pop[p]++;for(int u=1;u<M;u++)if(__builtin_parity(u&(a^p)))W[u]+=__builtin_parity(u&a)?2:-2;int s=score();if(commit){Y[i]=p;cur=s;}else{for(int j=0;j<25;j++)if(i!=j){C[a^Y[j]]++;C[p^Y[j]]--;}pop[a]++;pop[p]--;for(int u=1;u<M;u++)if(__builtin_parity(u&(a^p)))W[u]-=__builtin_parity(u&a)?2:-2;}return s;}
int main(int argc,char**argv){r=atoi(argv[1]);M=1<<(10-r);ymask=(1<<r)-1;for(int i=1;i<M;i++)if(i&ymask)allowed.push_back(i);int trials=atoi(argv[2]),steps=atoi(argv[3]);mt19937 rng(20261227);int found=0;set<array<int,25>>seen;map<vector<int>,int>hist;
 for(int t=0;t<trials;t++){
  if(t%4==0){vector<int>S=allowed;shuffle(S.begin(),S.end(),rng);for(int i=0;i<25;i++)Y[i]=S[i];}
  else if(t%4==1){for(int&i:Y)i=allowed[rng()%allowed.size()];}
  else{vector<int>S=allowed;shuffle(S.begin(),S.end(),rng);int n=17+rng()%7;for(int i=0;i<25;i++)Y[i]=i<n?S[i]:S[rng()%n];}
  init();memset(tabu,0,sizeof(tabu));int best=cur,bestY[25],last=0;copy(Y,Y+25,bestY);
  for(int k=1;k<=steps;k++){
   if(cur<best){best=cur;copy(Y,Y+25,bestY);last=k;}
   if(cur==0){array<int,25>A;copy(Y,Y+25,A.begin());sort(A.begin(),A.end());if(seen.insert(A).second){found++;for(int y:A)cout<<y<<" 0 ";cout<<endl;vector<int>h;for(int p:pop)if(p>1)h.push_back(p);sort(h.begin(),h.end());hist[h]++;}break;}
   if(k-last>80){copy(bestY,bestY+25,Y);init();for(int j=0;j<3;j++)mv(rng()%25,allowed[rng()%allowed.size()],true);memset(tabu,0,sizeof(tabu));last=k;}
   int bv=999,bi=-1,bp=-1,eq=0;
   for(int i=0;i<25;i++)for(int p=1;p<M;p++)if((p&ymask)&&p!=Y[i]){
    int s=mv(i,p,false);if(tabu[i][p]>k&&s>=best)continue;if(s<bv){bv=s;bi=i;bp=p;eq=1;}else if(s==bv&&rng()%++eq==0){bi=i;bp=p;}}
   if(bi<0){bi=rng()%25;bp=allowed[rng()%allowed.size()];}int a=Y[bi];mv(bi,bp,true);tabu[bi][a]=k+3+rng()%6;
  }
 }
 cerr<<"trials "<<trials<<" covers "<<found<<endl;for(auto [h,n]:hist){for(int i:h)cerr<<i<<",";cerr<<" count "<<n<<endl;}
}
