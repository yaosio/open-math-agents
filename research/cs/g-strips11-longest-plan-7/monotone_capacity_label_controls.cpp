#include "monotone_capacity_test_source.cpp"
int main(){
 mt19937 rng(71);int tests=0,vertices=0;
 for(n=6;n<=7;n++){N=1<<n;full=N==128?~U(0):(bit(N)-1);EVEN=0;for(int u=0;u<N;u++)if(!(__builtin_popcount((unsigned)u)&1))EVEN|=bit(u);fill(T,T+14,0);for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];allused=false;
  int mono=(1<<(n-4))-1;
  for(int z=0;z<300;z++){Node b;for(int e=0;e<2*n;e++)if(!((e%2)==0&&(mono>>(e/2)&1)))for(int p=0;p<2*n;p++)if(p!=e&&rng()%7==0)add(b,p,e);auto a=masks(b);int F[128],R[128];L=distances(a,0,F);if(L==0)continue;goal=0;while(F[goal]!=L)goal++;distances(a,goal,R,true);
   Node q;for(int e=0;e<2*n;e++){unsigned mm=b.a[e];while(mm){int p=__builtin_ctz(mm);mm&=mm-1;if(rng()%2==0)q.a[e]|=1u<<p;}}auto m=masks(q);
   int H[128],J[128];fill(H,H+N,255);fill(J,J+N,255);if(!phasebounds(a,m,H,J,F,R)){cerr<<"phase false rejection n"<<n<<" L"<<L<<endl;abort();}
   for(int u=0;u<N;u++)if(F[u]+R[u]==L){if(H[u]<F[u]||J[u]<R[u]){cerr<<"phase underestimate "<<n<<" "<<u<<" "<<H[u]<<" "<<F[u]<<" "<<J[u]<<" "<<R[u]<<endl;abort();}vertices++;}
   tests++;
  }
 }
 cout<<"Capacity phase-label controls "<<tests<<" random actual graphs, "<<vertices<<" shortest-corridor vertices, no underestimated bounds."<<endl;
}
