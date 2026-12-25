#include "causal_reset_test_source.cpp"
int main(){
 mt19937 rng(5143);long long paths=0,steps=0;
 for(n=3;n<=7;n++){
  N=1<<n;full=N==128?~U(0):bit(N)-1;EVEN=0;fill(T,T+14,0);fill(truth,truth+128,0);
  for(int u=0;u<N;u++){if(!(__builtin_popcount((unsigned)u)&1))EVEN|=bit(u);for(int p=0;p<2*n;p++)if((u>>(p/2)&1)==p%2){T[p]|=bit(u);truth[u]|=1u<<p;}}
  for(int e=0;e<2*n;e++)OLD[e]=T[e^1];INT[0]=full;for(int m=1;m<(1<<(2*n));m++){int p=__builtin_ctz((unsigned)m),a=m&(m-1);UNI[m]=UNI[a]|T[p];INT[m]=INT[a]&T[p];}
  for(int sample=0;sample<200;sample++){
   S actual;int density=5+rng()%35;
   for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(p!=e&&(int)(rng()%100)<density)actual.a[e]|=1u<<p;
   int D[128],parent[128];fill(D,D+N,-1);D[0]=0;queue<int>q;q.push(0);
   while(!q.empty()){int u=q.front();q.pop();for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(actual.a[e]>>p&1){if((u>>(p/2)&1)!=p%2)continue;int v=(u&~(1<<(e/2)))|((e%2)<<(e/2));if(D[v]<0){D[v]=D[u]+1;parent[v]=u;q.push(v);}}}
   for(goal=1;goal<N;goal++)if(D[goal]>0){
    L=D[goal];int path[129],u=goal;for(int j=L;j>=0;j--){path[j]=u;if(j)u=parent[u];}
    S min=actual;
    for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(min.a[e]>>p&1){
     min.a[e]&=~(1u<<p);bool ok=true;for(int j=0;j<L;j++){int i=__builtin_ctz((unsigned)(path[j]^path[j+1])),f=2*i+(path[j+1]>>i&1);if(!(min.a[f]&truth[path[j]])){ok=false;break;}}if(!ok)min.a[e]|=1u<<p;
    }
    // A minimal graph preserving the shortest path survives the pruning,
    // whether we use its exact edge graph or a relaxation with OR clauses.
    S exact=min;for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(min.a[e]>>p&1)addcl(exact,e,1u<<p);
    bool changed=false;assert(causalSigns(exact,guaranteed(exact),changed));
    for(int e=0;e<2*n;e++)assert((exact.a[e]&min.a[e])==min.a[e]);
    S relaxed=min;for(int e=0;e<2*n;e++){for(int p=0;p<2*n;p++)if(p!=e&&rng()%3==0)relaxed.a[e]|=1u<<p;for(int p=0;p<2*n;p++)if(min.a[e]>>p&1&&rng()%3==0)addcl(relaxed,e,(1u<<p)|(relaxed.a[e]&(1u<<(rng()%(2*n)))));}
    changed=false;assert(causalSigns(relaxed,guaranteed(relaxed),changed));for(int e=0;e<2*n;e++)assert((relaxed.a[e]&min.a[e])==min.a[e]);
    paths++;steps+=L;
   }
  }
 }
 cout<<"Causal sign pruning controls "<<paths<<" minimal BFS paths "<<steps<<" moves, exact and relaxed, no false rejection"<<endl;
}
