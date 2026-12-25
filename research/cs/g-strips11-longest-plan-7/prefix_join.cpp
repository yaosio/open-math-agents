// Meet-in-the-middle synthesis of shortest plans, with exact cross-rule cuts.
// Any qualifying output is independently BFS checked. Finite beams/permutation
// sample may miss solutions; unsuccessful join is not global impossibility.
#define main collect_main
#include "prefix_collect.cpp"
#undef main
using Bits=array<uint64_t,4>;
Bits pack(array<uint16_t,14>const&a){Bits b{};for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(a[e]>>p&1){int j=e*(2*n)+p;b[j/64]|=1ULL<<(j%64);}return b;}
bool subset(Bits const&a,Bits const&b){return !( (a[0]&~b[0])|(a[1]&~b[1])|(a[2]&~b[2])|(a[3]&~b[3]));}
array<uint16_t,14> transform(array<uint16_t,14>const&a,vector<int>const&perm,int g){
 array<uint16_t,14>b{};
 auto rename=[&](int p){int i=perm[p/2];return 2*i+(p%2)^((g>>i)&1);};
 for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(a[e]>>p&1){int pp=p;if(p/2==e/2)pp^=1;b[rename(e^1)]|=1<<rename(pp);}
 return b;
}
struct Candidate {Node s;array<uint16_t,14> al;Bits rules,allow;};
vector<Candidate> read_file(char const*filename,int&depth){ifstream f(filename);int nn,num;f>>nn>>depth>>num;if(nn!=n||!f)abort();vector<Candidate>a;for(int j=0;j<num;j++){Candidate c;int x;f>>x;c.s.x=x;for(int e=0;e<2*n;e++)f>>c.s.a[e];if(!f)abort();c.s.used=n;int F[128];auto m=masks(c.s);distances(m,0,F);if(F[x]!=depth)abort();c.al=allowed(m,F,x,depth);c.rules=pack(c.s.a);c.allow=pack(c.al);a.push_back(c);}return a;}
int main(int argc,char**argv){
 n=atoi(argv[1]);L=atoi(argv[2]);int reps=argc>5?atoi(argv[5]):1;N=1<<n;full=N==128?~U(0):(bit(N)-1);for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 int t,s;auto A=read_file(argv[3],t),B=read_file(argv[4],s);if(t+s!=L)abort();vector<int> groups[128];for(int i=0;i<(int)A.size();i++)groups[A[i].s.x].push_back(i);
 long long pairs=0,pass1=0,pass2=0;int best=0;auto start=chrono::steady_clock::now();mt19937 rng(332);
 for(int rep=0;rep<reps;rep++){
  vector<int>perm(n);iota(perm.begin(),perm.end(),0);if(rep)shuffle(perm.begin(),perm.end(),rng);
  vector<int> bx;for(auto&b:B){int x=0;for(int i=0;i<n;i++)x|=((b.s.x>>i)&1)<<perm[i];bx.push_back(x);}
  for(int x=0;x<N;x++)if(!groups[x].empty()){
   vector<Candidate>C;C.reserve(B.size());for(int j=0;j<(int)B.size();j++){auto&b=B[j];Candidate c;c.s.a=transform(b.s.a,perm,x^bx[j]);c.al=transform(b.al,perm,x^bx[j]);c.rules=pack(c.s.a);c.allow=pack(c.al);c.s.x=x^bx[j];C.push_back(c);}
   for(int i:groups[x]){auto&a=A[i];for(auto&c:C){pairs++;if(!subset(c.rules,a.allow))continue;pass1++;if(!subset(a.rules,c.allow))continue;pass2++;
    Node z=a.s;for(int e=0;e<2*n;e++){unsigned m=c.s.a[e];while(m){int p=__builtin_ctz(m);m&=m-1;add(z,p,e);}}
    int D[128];distances(masks(z),0,D);int g=c.s.x;
    if(D[g]==255)abort();
    if(D[g]>best){best=D[g];cout<<"BEST join "<<best<<" pairs "<<pairs<<" pass1 "<<pass1<<" pass2 "<<pass2<<endl;}
    if(D[g]>=L){output(z,g,D[g]);return 0;}
   }}
  }
  cout<<"completed permutation "<<rep<<" pairs "<<pairs<<" pass1 "<<pass1<<" pass2 "<<pass2<<" best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"UNKNOWN retained prefixes only"<<endl;
}
