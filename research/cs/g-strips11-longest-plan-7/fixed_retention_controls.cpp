#include "fixed_retention_test_source.cpp"
int main(){
 mt19937 rng(2729);int cases=0,positive=0;
 for(n=2;n<=4;n++){
  N=1<<n;full=bit(N)-1;EVEN=0;fill(T,T+14,0);fill(truth,truth+128,0);
  for(int u=0;u<N;u++){if(!(__builtin_popcount((unsigned)u)&1))EVEN|=bit(u);for(int p=0;p<2*n;p++)if((u>>(p/2)&1)==p%2){T[p]|=bit(u);truth[u]|=1u<<p;}}
  for(int e=0;e<2*n;e++)OLD[e]=T[e^1];INT[0]=full;for(int m=1;m<(1<<(2*n));m++){int p=__builtin_ctz((unsigned)m),a=m&(m-1);UNI[m]=UNI[a]|T[p];INT[m]=INT[a]&T[p];}
  for(int sample=0;sample<50;sample++){
   vector<pair<int,int>>A;for(int p=0;p<2*n;p++)for(int e=0;e<2*n;e++)if(p!=e)A.emplace_back(p,e);
   shuffle(A.begin(),A.end(),rng);A.resize(min((int)A.size(),5+int(rng()%7)));
   int k=1+rng()%A.size();fill(fixedMask,fixedMask+14,0);S s;
   for(int j=0;j<(int)A.size();j++){auto[p,e]=A[j];s.a[e]|=1u<<p;if(j<k){fixedMask[e]|=1u<<p;addcl(s,e,1u<<p);}}
   goal=1+rng()%(N-1);L=1+rng()%(N-1);if(L%2!=__builtin_popcount((unsigned)goal)%2)L++;if(L>=N)L-=2;if(L<=0)L=1;
   bool actual=false;for(unsigned mask=0;mask<(1u<<(A.size()-k));mask++){
    int D[128];fill(D,D+N,-1);D[0]=0;queue<int>q;q.push(0);
    while(!q.empty()){int u=q.front();q.pop();for(int j=0;j<(int)A.size();j++)if(j<k||(mask>>(j-k)&1)){auto[p,e]=A[j];if((u>>(p/2)&1)!=p%2)continue;int v=(u&~(1<<(e/2)))|((e%2)<<(e/2));if(D[v]<0){D[v]=D[u]+1;q.push(v);}}}
    if(D[goal]>=L){actual=true;break;}
   }
   stopped=false;nodes=0;best=0;bool ans=dfs(s);assert(ans==actual);cases++;positive+=actual;
  }
 }
 cerr<<"Fixed-retention exhaustive subset controls "<<cases<<" positive "<<positive<<endl;
}
