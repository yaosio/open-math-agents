// Topological-order-only causal upper bound over every complement pairing.
// No claim that bounds are attained; each chain is increasing in this order.
#include<bits/stdc++.h>
using namespace std;
int term[14],lam[7];long long remain=0,remainpairs=0,dualcut=0;int dbest=0;
int mate[14],v[14],sg[14];long long hist[141]{};long long pairs=0,term_survive=0;int best=0;

int dual(){
 // weights scaled by 4 (exact integer arithmetic)
 int dp[14]{},b1=0,b2=0,who=-1,answer=0;
 for(int i=1;i<14;i++){
  int w=4+(term[i]?-lam[v[i]]:lam[v[i]]);
  dp[i]=w+(who==mate[i]?b2:b1);
  if(dp[i]>b1){b2=b1;b1=dp[i];who=i;}
  else if(dp[i]>b2)b2=dp[i];
  if(term[i])answer+=dp[i];
 }
 for(int j=0;j<7;j++)answer+=(j==v[0]?lam[j]:max(0,lam[j]));
 return answer;
}
int improve(int z){
 for(int i=0;i<14;i++)term[i]=sg[i]==(z>>v[i]&1);
 fill(lam,lam+7,0);int best=dual();
 // Coordinate descent over exact half/quarter and whole weights.
 for(int sweep=0;sweep<4;sweep++){
  int prev=best;
  for(int j=0;j<7;j++){int chosen=lam[j],old=chosen;
   for(int q=-12;q<=12;q+=1){lam[j]=q;int u=dual();if(u<best){best=u;chosen=q;}}
   lam[j]=chosen;if(best<204)return best;
  }
  if(best==prev)break;
 }
 return best;
}

void rec(int used,int n){if(n==7){pairs++;int mx=0;bool any=false;for(int z=0;z<128;z++){int t[14],C[14],b[14];for(int i=0;i<14;i++)t[i]=sg[i]==(z>>v[i]&1);if(t[0])continue;int s=0;for(int i=13;i>=0;i--){s+=t[i];C[i]=s;}C[0]=0;for(int i=0;i<14;i++)b[i]=min(C[i],C[mate[i]]+t[i]);int total=0;for(int i=0;i<14;i++)if(i<mate[i]){int q=mate[i],sum=b[i]+b[q];if(q==i+1)sum=min(sum,C[i]);total+=sum;}if(total>=51){term_survive++;int q=improve(z);total=min(total,q/4);if(q<204)dualcut++;if(total>=51){remain++;any=true;dbest=max(dbest,total);}}mx=max(mx,total);}remainpairs+=any;hist[mx]++;if(mx>best){best=mx;cout<<"BEST "<<best<<" pairing";for(auto x:mate)cout<<" "<<x;cout<<endl;}return;}int a=0;while(used>>a&1)a++;for(int b=a+1;b<14;b++)if(!(used>>b&1)){mate[a]=b;mate[b]=a;v[a]=v[b]=n;sg[a]=0;sg[b]=1;rec(used|1<<a|1<<b,n+1);}}
int main(){rec(0,0);cout<<"pairings "<<pairs<<" histogram";long long cut=0;for(int i=0;i<141;i++)if(hist[i]){cout<<" "<<i<<":"<<hist[i];if(i<51)cut+=hist[i];}cout<<"\ncut "<<cut<<" term survivors "<<term_survive<<" dualcut "<<dualcut<<" remaining "<<remain<<" remaining pairing shapes "<<remainpairs<<" best "<<best<<endl;}
