#define main prefix_main
#include "prefix_collect.cpp"
#undef main
int diameter(Mask const&M){int best=0;for(int s=0;s<N;s++){U f=bit(s),z=f;int d=0;while((f=step(f,M)&~z)){z|=f;d++;}best=max(best,d);}return best;}
int main(int argc,char**argv){
 ifstream f(argv[1]);int Ntop;f>>n>>Ntop;N=1<<n;full=N==128?~U(0):bit(N)-1;
 for(int u=0;u<N;u++)for(int p=0;p<2*n;p++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 mt19937 rng(5539);int trials=atoi(argv[2]);for(int t=0;t<Ntop;t++){unsigned long long raw;int k;f>>raw>>k;vector<vector<int>>B(k);for(auto&b:B){int z;f>>z;b.resize(z);for(int&e:b)f>>e;}
  vector<vector<unsigned>>opts(2*n);
  for(auto&b:B)for(int e:b){auto&z=opts[e];for(unsigned m=0;m<(1u<<b.size());m++){unsigned a=0;bool ok=true;for(int j=0;j<(int)b.size();j++)if(m>>j&1){int p=b[j];if(p/2==e/2||(a>>(p^1)&1)){ok=false;break;}a|=1u<<p;}if(ok)z.push_back(a);}z.push_back(1u<<(e^1));}
  Node a,bestA;int cur=0,best=0;
  for(int c=0;c<trials;c++){Node x=a;bool restart=(c%100==0);for(int e=0;e<2*n;e++)if(restart||rng()%10==0)x.a[e]=opts[e][rng()%opts[e].size()];
   int d=diameter(masks(x));if(restart||d>cur||(d==cur&&rng()%3==0)||(rng()%24==0)){a=x;cur=d;}if(d>best){best=d;bestA=x;}
  }
  cout<<"type "<<t<<" raw "<<raw<<" observed "<<best<<" rules ";for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(bestA.a[e]>>p&1)cout<<lit(p)<<">"<<lit(e)<<" ";cout<<endl;
 }
}
