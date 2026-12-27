#include<bits/stdc++.h>
using namespace std;
int Y[25],C[32],W[32],pop[32],tabu[25][32],cur;
int score(){int s=0;for(int d=1;d<32;d++)s+=max(0,8-C[d]);int supp=0;for(int y=1;y<32;y++)supp+=pop[y]>0;s+=max(0,31-supp-2*C[0]);for(int u=1;u<32;u++)s+=max(0,abs(W[u])-9)/2;return s;}
void init(){memset(C,0,sizeof(C));memset(W,0,sizeof(W));memset(pop,0,sizeof(pop));for(int y:Y){pop[y]++;for(int u=1;u<32;u++)W[u]+=__builtin_parity(u&y)?-1:1;}for(int i=0;i<25;i++)for(int j=0;j<i;j++)C[Y[i]^Y[j]]++;cur=score();}
int mv(int i,int p,bool commit){int a=Y[i];if(a==p)return cur;for(int j=0;j<25;j++)if(i!=j){C[a^Y[j]]--;C[p^Y[j]]++;}pop[a]--;pop[p]++;for(int u=1;u<32;u++)if(__builtin_parity(u&(a^p)))W[u]+=__builtin_parity(u&a)?2:-2;int s=score();if(commit){Y[i]=p;cur=s;}else{for(int j=0;j<25;j++)if(i!=j){C[a^Y[j]]++;C[p^Y[j]]--;}pop[a]++;pop[p]--;for(int u=1;u<32;u++)if(__builtin_parity(u&(a^p)))W[u]-=__builtin_parity(u&a)?2:-2;}return s;}
int main(int argc,char**argv){int trials=atoi(argv[1]),steps=atoi(argv[2]);mt19937 rng(20261227);int found=0;set<array<int,25>>seen;map<vector<int>,int>hist;
 for(int t=0;t<trials;t++){
  if(t%4==0){vector<int>S(31);iota(S.begin(),S.end(),1);shuffle(S.begin(),S.end(),rng);for(int i=0;i<25;i++)Y[i]=S[i];}
  else if(t%4==1){for(int&i:Y)i=1+rng()%31;}
  else{vector<int>S(31);iota(S.begin(),S.end(),1);shuffle(S.begin(),S.end(),rng);int n=17+rng()%7;for(int i=0;i<25;i++)Y[i]=i<n?S[i]:S[rng()%n];}
  init();memset(tabu,0,sizeof(tabu));int best=cur,bestY[25],last=0;copy(Y,Y+25,bestY);
  for(int k=1;k<=steps;k++){
   if(cur<best){best=cur;copy(Y,Y+25,bestY);last=k;}
   if(cur==0){array<int,25>A;copy(Y,Y+25,A.begin());sort(A.begin(),A.end());if(seen.insert(A).second){found++;for(int y:A)cout<<y<<" 0 ";cout<<endl;vector<int>h;for(int p:pop)if(p>1)h.push_back(p);sort(h.begin(),h.end());hist[h]++;}break;}
   if(k-last>80){copy(bestY,bestY+25,Y);init();for(int j=0;j<3;j++)mv(rng()%25,1+rng()%31,true);memset(tabu,0,sizeof(tabu));last=k;}
   int bv=999,bi=-1,bp=-1,eq=0;
   for(int i=0;i<25;i++)for(int p=1;p<32;p++)if(p!=Y[i]){
    int s=mv(i,p,false);if(tabu[i][p]>k&&s>=best)continue;if(s<bv){bv=s;bi=i;bp=p;eq=1;}else if(s==bv&&rng()%++eq==0){bi=i;bp=p;}}
   if(bi<0){bi=rng()%25;bp=1+rng()%31;}int a=Y[bi];mv(bi,bp,true);tabu[bi][a]=k+3+rng()%6;
  }
 }
 cerr<<"trials "<<trials<<" covers "<<found<<endl;for(auto [h,n]:hist){for(int i:h)cerr<<i<<",";cerr<<" count "<<n<<endl;}
}
