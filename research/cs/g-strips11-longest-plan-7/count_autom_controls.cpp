#include "count_autom_test_source.cpp"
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
    U path[129];copy(dom,dom+L+1,path);countmode=true;fill(targetCount,targetCount+n,0);for(int j=0;j<L;j++)targetCount[__builtin_ctz((unsigned)(first(path[j])^first(path[j+1])))]++;U tr[129][14];unsigned fp[129];
    auto check=[&](S const&candidate){
     auto a=avail(candidate);for(int j=0;j<L;j++){fp[j]=0;for(int i=0;i<n;i++){int d=1<<i;tr[j][2*i]=dom[j]&a[2*i]&(dom[j+1]<<d);tr[j][2*i+1]=dom[j]&a[2*i+1]&(dom[j+1]>>d);}}
     if(!countFilter(candidate,tr,fp)||!causalAutomaton(candidate,tr,fp)){cerr<<"FALSE REJECTION n "<<n<<" L "<<L<<endl;abort();}
     for(int j=0;j<=L;j++)assert(dom[j]&path[j]);
     for(int j=0;j<L;j++){int u=first(path[j]),v=first(path[j+1]),i=__builtin_ctz((unsigned)(u^v)),e=2*i+(v>>i&1);assert(tr[j][e]&bit(u));if(fp[j]){unsigned guards=actual.a[e]&truth[u];assert(__builtin_popcount(guards)==1&&(guards&fp[j]));}}
    };
    check(actual);
    S relaxed;for(int e=0;e<2*n;e++){relaxed.a[e]=actual.a[e];for(int p=0;p<2*n;p++)if(p!=e&&rng()%3==0)relaxed.a[e]|=1u<<p;for(int p=0;p<2*n;p++)if(actual.a[e]>>p&1&&rng()%3==0)addcl(relaxed,e,(1u<<p)|(relaxed.a[e]&(1u<<(rng()%(2*n)))));}
    for(int j=1;j<L;j++)for(int v=0;v<N;v++)if((__builtin_popcount((unsigned)v)&1)==j%2&&rng()%8==0)dom[j]|=bit(v);
    check(relaxed);
    paths++;steps+=L;
   }
  }
 }
 cout<<"Count and causal automaton independent BFS controls "<<paths<<" paths "<<steps<<" moves, exact and relaxed, no false rejection"<<endl;
}
