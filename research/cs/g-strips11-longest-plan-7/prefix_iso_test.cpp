#define main beam_main
#include "prefix_beam_iso.cpp"
#undef main
int main(){
 std::mt19937 g(817);int tests=0;for(n=3;n<=7;n++){
 for(int k=0;k<4000;k++){
  Node a;for(int q=0;q<15;q++){int p=g()%(2*n),e=g()%(2*n);if(p!=e&&g()%4==0)add(a,p,e);}a.x=g()%(1<<n);
  vector<int> perm(n);iota(perm.begin(),perm.end(),0);shuffle(perm.begin(),perm.end(),g);
  Node b;for(int p=0;p<2*n;p++)for(int e=0;e<2*n;e++)if(a.a[e]>>p&1)b.a[2*perm[e/2]+e%2]|=1<<(2*perm[p/2]+p%2);
  for(int i=0;i<n;i++)if(a.x>>i&1)b.x|=1<<perm[i];
  if(key(a)!=key(b)){cerr<<"key mismatch n "<<n<<endl;abort();}
  tests++;
 }
 }cout<<"Exact canonical key relabel controls "<<tests<<" passed"<<endl;
}
