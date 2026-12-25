// Independent direct BFS vs packed phase BFS on thousands of small
// monotone graph updates and literal activation predicates.
#define main collect_main
#include "prefix_collect.cpp"
#undef main
int main(){mt19937 r(551);long long tests=0,queries=0;
 for(int n0:{4,5}){n=n0;N=1<<n;full=bit(N)-1;int k=7-n;memset(T,0,sizeof T);memset(OLD,0,sizeof OLD);for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
  for(int it=0;it<1000;it++){Node a;for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(p!=e&&r()%100<25)a.a[e]|=1<<p;
   vector<Mask>ph;vector<int>trig;ph.push_back(masks(a));for(int j=0;j<k;j++){trig.push_back(r()%(2*n));for(int e=0;e<2*n;e++)if(r()%5==0)a.a[e]=1<<(e^1);ph.push_back(masks(a));}
   Mask M{};for(int e=0;e<2*n;e++)for(int j=0;j<=k;j++)M[e]|=ph[j][e]<<(j*N);U act=0;for(int j=0;j<k;j++)act|=T[trig[j]]<<(j*N);
   for(int s=0;s<N;s++){int D[128],F[128];fill(D,D+128,255);fill(F,F+128,255);D[s]=0;queue<int>q;q.push(s);while(!q.empty()){
    int u=q.front();q.pop();int p=u/N,x=u%N;for(int j=0;j<n;j++){int v=x^(1<<j),e=2*j+(v>>j&1),y=p*N+v;if(ph[p][e]&bit(x)&&D[y]==255){D[y]=D[u]+1;q.push(y);}}
    if(p<k&&(T[trig[p]]&bit(x))&&D[u+N]==255){D[u+N]=D[u]+1;q.push(u+N);}
   }
   U f=bit(s),seen=f;int d=0;while(f){U z=f;while(z){int u=first(z);z&=z-1;F[u]=d;}U q=0;for(int i=0;i<n;i++){int v=1<<i;q|=((f&M[2*i])>>v)|((f&M[2*i+1])<<v);}q|=(f&act)<<N;f=q&~seen;seen|=f;d++;}
   for(int u=0;u<(k+1)*N;u++)assert(F[u]==D[u]);queries++;
   }tests++;
  }
 }
 cout<<"Direct independent packed phase BFS controls "<<tests<<" graph sequences, "<<queries<<" starts PASS\n";
}
