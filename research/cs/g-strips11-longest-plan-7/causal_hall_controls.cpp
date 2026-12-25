#include "causal_hall_test_source.cpp"
int main(){
 mt19937 rng(5143);long long paths=0,steps=0;
 for(n=3;n<=7;n++){
  N=1<<n;full=N==128?~U(0):bit(N)-1;EVEN=0;fill(T,T+14,0);fill(truth,truth+128,0);
  for(int u=0;u<N;u++){if(!(__builtin_popcount((unsigned)u)&1))EVEN|=bit(u);for(int p=0;p<2*n;p++)if((u>>(p/2)&1)==p%2){T[p]|=bit(u);truth[u]|=1u<<p;}}
  for(int e=0;e<2*n;e++)OLD[e]=T[e^1];INT[0]=full;for(int m=1;m<(1<<(2*n));m++){int p=__builtin_ctz((unsigned)m),a=m&(m-1);UNI[m]=UNI[a]|T[p];INT[m]=INT[a]&T[p];}
  for(int sample=0;sample<200;sample++){
   S actual;int density=5+rng()%35;
   for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(p!=e&&(int)(rng()%100)<density){actual.a[e]|=1u<<p;addcl(actual,e,1u<<p);}
   // Independent elementary BFS over rule list.
   int D[128],parent[128];fill(D,D+N,-1);D[0]=0;queue<int>q;q.push(0);
   while(!q.empty()){int u=q.front();q.pop();for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(actual.a[e]>>p&1){if((u>>(p/2)&1)!=p%2)continue;int v=(u&~(1<<(e/2)))|((e%2)<<(e/2));if(D[v]<0){D[v]=D[u]+1;parent[v]=u;q.push(v);}}}
   for(goal=1;goal<N;goal++)if(D[goal]>0&&D[goal]+n<=128){
    L=D[goal];U dom[129]={};int u=goal;for(int j=L;j>=0;j--){dom[j]=bit(u);if(j)u=parent[u];}
    if(!causalHall(actual,avail(actual),dom)){cerr<<"FALSE REJECTION n "<<n<<" L "<<L<<endl;abort();}
    S relaxed;for(int e=0;e<2*n;e++){relaxed.a[e]=actual.a[e];for(int p=0;p<2*n;p++)if(p!=e&&rng()%3==0)relaxed.a[e]|=1u<<p;for(int p=0;p<2*n;p++)if(actual.a[e]>>p&1&&rng()%3==0)addcl(relaxed,e,(1u<<p)|(relaxed.a[e]&(1u<<(rng()%(2*n)))));}
    for(int j=1;j<L;j++)for(int v=0;v<N;v++)if((__builtin_popcount((unsigned)v)&1)==j%2&&rng()%8==0)dom[j]|=bit(v);
    if(!causalHall(relaxed,avail(relaxed),dom)){cerr<<"FALSE RELAXED n "<<n<<" L "<<L<<endl;abort();}
    paths++;steps+=L;
   }
  }
 }
 cout<<"Causal Hall independent BFS controls "<<paths<<" paths "<<steps<<" moves, exact and relaxed, no false rejection"<<endl;
}
