// Topological-order-only causal upper bound over every complement pairing.
// No claim that bounds are attained; each chain is increasing in this order.
#include<bits/stdc++.h>

using namespace std;using Z=__uint128_t;string str(Z x){if(!x)return "0";string s;while(x){s+=char(48+x%10);x/=10;}reverse(s.begin(),s.end());return s;}Z exactunique=0,weighted=0,orderupper=0,jensen=0;long long fact[15];
int term[14],lam[7];long long remain=0,remainpairs=0,dualcut=0,flowcut=0;int dbest=0;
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


struct E{int v,rev,cap,cost;};
int flowbound(int *cap){
 constexpr int S=28,T=29,N=30;vector<E>g[N];
 auto add=[&](int u,int v,int c,int w){g[u].push_back({v,(int)g[v].size(),c,w});g[v].push_back({u,(int)g[u].size()-1,0,-w});};
 for(int i=1;i<14;i++)if(cap[i]){
  add(S,2*i,7,0);add(2*i,2*i+1,cap[i],-1);
  if(term[i])add(2*i+1,T,1,0);
  for(int j=i+1;j<14;j++)if(cap[j]&&mate[i]!=j)add(2*i+1,2*j,7,0);
 }
 int cost=0;
 for(int f=0;f<7;f++){
  int d[N],pa[N],pe[N];bool in[N]{};fill(d,d+N,1000000);d[S]=0;queue<int>q;q.push(S);in[S]=true;
  while(!q.empty()){int u=q.front();q.pop();in[u]=false;for(int j=0;j<(int)g[u].size();j++){auto&e=g[u][j];if(e.cap&&d[e.v]>d[u]+e.cost){d[e.v]=d[u]+e.cost;pa[e.v]=u;pe[e.v]=j;if(!in[e.v]){q.push(e.v);in[e.v]=true;}}}}
  if(d[T]==1000000)return 0;cost-=d[T];for(int u=T;u!=S;u=pa[u]){auto&e=g[pa[u]][pe[u]];e.cap--;g[u][e.rev].cap++;}
 }
 return cost;
}


void count_order(){
 // Canonical unconditional row is represented by its own complement.
 // Non-tautological guard subsets choose at most one sign per variable.
 int P[14]{},A[14]{},totalrow[14]{1};Z raw=1,unique=1;
 for(int i=1;i<14;i++){
  int seen[7]{};for(int j=0;j<i;j++)seen[v[j]]++;
  int all=1;for(int j=0;j<7;j++)if(j!=v[i])all*=1+seen[j];
  int total=all+int(mate[i]<i);totalrow[i]=total;
  P[i]=(i==mate[i-1])?1:all/(1+seen[v[i-1]]);
  A[i]=total-P[i];raw*=total;unique*=P[i];
 }
 Z dp[15]{};dp[0]=1;
 for(int l=0;l<14;l++){Z q=dp[l]*(l?A[l]:1);for(int r=l;r<14;r++){if(r>l)q*=P[r];dp[r+1]+=q*fact[r-l+1];}}
 // Uniform random canonical graph conditioned on this topological order:
 // at time i, future vertex j is available iff all its parents precede i.
 // Joint convexity of product(1/a_i) then Jensen gives a lower
 // bound on expected probability of this exact random topo-sort order.
 constexpr Z S=1<<20;Z lower=raw;
 for(int i=0;i<14;i++){
   int seen[7]{};for(int k=0;k<i;k++)seen[v[k]]++;
   Z ei=0;
   for(int j=i;j<14;j++){
    int options=1;for(int k=0;k<7;k++)if(k!=v[j])options*=1+seen[k];
    options+=int(mate[j]<i);
    ei+=(Z(options)*S+totalrow[j]-1)/totalrow[j];
   }
   assert(ei>=S);lower=lower*S/ei;
 }
 assert(~Z(0)-weighted>=dp[14]&&~Z(0)-jensen>=lower);
 exactunique+=unique;weighted+=dp[14];orderupper+=raw;jensen+=lower;
}

void rec(int used,int n){if(n==7){pairs++;int mx=0;bool any=false;for(int z=0;z<128;z++){int t[14],C[14],b[14];for(int i=0;i<14;i++)t[i]=sg[i]==(z>>v[i]&1);if(t[0])continue;int s=0;for(int i=13;i>=0;i--){s+=t[i];C[i]=s;}C[0]=0;for(int i=0;i<14;i++)b[i]=min(C[i],C[mate[i]]+t[i]);int total=0;for(int i=0;i<14;i++)if(i<mate[i]){int q=mate[i],sum=b[i]+b[q];if(q==i+1)sum=min(sum,C[i]);total+=sum;}if(total>=51){term_survive++;int q=improve(z);total=min(total,q/4);if(q<204)dualcut++;if(total>=51){int u=flowbound(b);if(u<51)flowcut++;total=min(total,u);}if(total>=51){remain++;any=true;dbest=max(dbest,total);}}mx=max(mx,total);}remainpairs+=any;hist[mx]++;if(mx<51)count_order();if(mx>best){best=mx;cout<<"BEST "<<best<<" pairing";for(auto x:mate)cout<<" "<<x;cout<<endl;}return;}int a=0;while(used>>a&1)a++;for(int b=a+1;b<14;b++)if(!(used>>b&1)){mate[a]=b;mate[b]=a;v[a]=v[b]=n;sg[a]=0;sg[b]=1;rec(used|1<<a|1<<b,n+1);}}
int main(){fact[0]=1;for(int i=1;i<=14;i++)fact[i]=fact[i-1]*i;rec(0,0);cout<<"pairings "<<pairs<<" histogram";long long cut=0;for(int i=0;i<141;i++)if(hist[i]){cout<<" "<<i<<":"<<hist[i];if(i<51)cut+=hist[i];}cout<<"\ncut "<<cut<<" term survivors "<<term_survive<<" dualcut "<<dualcut<<" flowcut "<<flowcut<<" remaining "<<remain<<" remaining pairing shapes "<<remainpairs<<" best "<<best<<endl;Z sym=fact[7]*128;cout<<"unique-order exact "<<str(exactunique)<<" weighted numerator "<<str(weighted)<<" jensen lower "<<str(jensen)<<" raw upper "<<str(orderupper)<<" symmetry "<<str(sym)<<" factorial "<<fact[14]<<endl;}
