// Exact abstract phase upper for rank-two complement-incidence core
// with k pendant leaf variables. By bridge rearrangement, every leaf
// activates inward at most once during core work, outward moves last.
// Each activation has a single core literal trigger (earlier leaf/
// unconditional trigger can be moved immediately, losing a long phase).
// Core rows become unconditional on first chosen activated leaf flag.
// Allow arbitrary attachment bin at each event, subsuming every topology.
#define main collect_main
#include "prefix_collect.cpp"
#undef main
struct Core{
 vector<vector<int>>B,opts;vector<int>stride;vector<vector<U>>rowmask;vector<uint8_t>diam,strong;int size=1,k,threshold,Mmax;int idxType;
 long long base=0,high=0,seq=0,tests=0,strongcut=0,diamcut=0;int best=0;bool found=false;auto now(){return chrono::steady_clock::now();}
 vector<array<U,14>>phase;vector<vector<int>>trigger;vector<int>change;vector<int>index;vector<int>baseopts;
 Core(vector<vector<int>>b,int kk,int max,int i):B(b),k(kk),threshold(51-kk),Mmax(max),idxType(i){
  opts.resize(2*n);stride.resize(2*n);rowmask.resize(2*n);
  for(auto&q:B)for(int e:q){for(int m=0;m<(1<<(int)q.size());m++){int z=0;bool ok=true;for(int j=0;j<(int)q.size();j++)if(m>>j&1){int p=q[j];if(p/2==e/2||(z>>(p^1)&1)){ok=false;break;}z|=1<<p;}if(ok)opts[e].push_back(z);}opts[e].push_back(1<<(e^1));}
  for(int e=0;e<2*n;e++){stride[e]=size;size*=opts[e].size();for(auto q:opts[e]){U m=0;for(int p=0;p<2*n;p++)if(q>>p&1)m|=T[p];rowmask[e].push_back(m&OLD[e]);}}
  diam.resize(size,255);strong.resize(size,255);phase.resize(k+1);trigger.resize(k);change.resize(k);index.resize(k+1);baseopts.resize(2*n);
 }
 void masksOf(int id,array<U,14>&m){for(int e=0;e<2*n;e++)m[e]=rowmask[e][id/stride[e]%opts[e].size()];}
 int dOf(int id,array<U,14>const&m){
  if(diam[id]!=255)return diam[id];int best=0;
  for(int s=0;s<N;s++){U f=bit(s),seen=f;int t=0;while((f=step(f,m)&~seen)){seen|=f;t++;}best=max(best,t);}
  diam[id]=best;return best;
 }
 bool isStrong(int id,array<U,14>const&m){if(strong[id]!=255)return strong[id];for(int rev=0;rev<2;rev++){U f=1,s=1;while((f=step(f,m,rev)&~s))s|=f;if(s!=full)return strong[id]=0;}return strong[id]=1;}
 bool testTriggers(vector<int>&p,int d,Mask const&m,U act,U finalmask){
  if(d<k){for(int x:trigger[d]){p[d]=x;U a=act|(T[x]<<(d*N));if(testTriggers(p,d+1,m,a,finalmask))return true;}return false;}
  tests++;for(int s=0;s<N;s++){U f=bit(s),seen=f;int t=0;while(f){if(t>=threshold&&(f&finalmask)){
    int g=first(f&finalmask)-k*N;best=max(best,t);cout<<"ABSTRACT "<<t<<" type "<<idxType<<" base "<<index[0]<<" start "<<s<<" goal "<<g<<" triggers";for(int x:p)cout<<" "<<x;cout<<" changes";for(int x:change)cout<<" "<<x;cout<<endl;
    // Construct original seven-variable candidate with selected phase flags.
    Node b;for(int e=0;e<2*n;e++)b.a[e]=opts[e][index[0]/stride[e]%opts[e].size()];
    for(int j=0;j<k;j++){int v=n+j;b.a[2*v+1]=1<<p[j];b.a[2*v]=1<<(2*v+1);for(int e=0;e<2*n;e++)if(change[j]>>e&1)b.a[e]|=1<<(2*v+1);}
    ofstream o("rank2-abstract-"+to_string(idxType)+".rules");for(int e=0;e<14;e++)for(int y=0;y<14;y++)if(b.a[e]>>y&1)o<<y<<" "<<e<<"\n";
    cout<<"ABSTRACT controls require independent actual graph BFS; no proof either way for this type yet."<<endl;return true;
   }U q=0;for(int i=0;i<n;i++){int z=1<<i;q|=((f&m[2*i])>>z)|((f&m[2*i+1])<<z);}q|=(f&act)<<N;f=q&~seen;seen|=f;t++;}
  }return false;
 }
 bool runSeq(int id,int d,int sum){
  masksOf(id,phase[d]);int D=dOf(id,phase[d]);index[d]=id;
  if(sum+D+(k-d)*Mmax+k<threshold){diamcut++;return false;}
  if(isStrong(id,phase[d])&&sum+d+(k-d)*(n+1)+Mmax<threshold){strongcut++;return false;}
  if(d==k){seq++;Mask m{};for(int e=0;e<2*n;e++)for(int i=0;i<=k;i++)m[e]|=phase[i][e]<<(i*N);
   vector<int>p(k);return testTriggers(p,0,m,0,full<<(k*N));}
  // Empty update can be triggered in any core bin. Nonempty update
  // uniquely fixes its bin. No row becomes unconditionally disabled later.
  trigger[d].clear();for(int l=0;l<2*n;l++)trigger[d].push_back(l);change[d]=0;
  if(runSeq(id,d+1,sum+D))return true;
  for(auto&B:B){int bits=0;for(int e:B)if(id/stride[e]%opts[e].size()!=opts[e].size()-1)bits|=1<<e;
   for(int b=bits;b;b=(b-1)&bits){int next=id;for(int q=b;q;q&=q-1){int e=__builtin_ctz((unsigned)q);next+=(opts[e].size()-1-id/stride[e]%opts[e].size())*stride[e];}trigger[d]=B;change[d]=b;if(runSeq(next,d+1,sum+D))return true;}
  }return false;
 }
 void run(int a,int b){auto t=now();for(int id=a;id<min(b,size);id++){base++;array<U,14>m{};masksOf(id,m);int D=dOf(id,m);if(D+k*Mmax+k<threshold)continue;high++;
  if(runSeq(id,0,0)){found=true;break;}
  if(base%10000==0)cout<<"PROGRESS base "<<base<<" high "<<high<<" seq "<<seq<<" BFS "<<tests<<" seconds "<<chrono::duration<double>(now()-t).count()<<endl;
 }
 cout<<"DONE type "<<idxType<<" begin "<<a<<" end "<<(found?a+base:min(b,size))<<" base "<<base<<" high "<<high<<" seq "<<seq<<" tests "<<tests<<" strongcut "<<strongcut<<" diametercut "<<diamcut<<" abstract "<<found<<" seconds "<<chrono::duration<double>(now()-t).count()<<endl;
 }
};
int main(int argc,char**argv){ifstream f(argv[1]);int nT;f>>n>>nT;N=1<<n;full=bit(N)-1; // n4/5 only
 for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 int type=atoi(argv[2]),begin=atoi(argv[3]),end=atoi(argv[4]);for(int i=0;i<nT;i++){unsigned long long c;int d;f>>c>>d;vector<vector<int>>B(d);for(auto&b:B){int k;f>>k;b.resize(k);for(int&x:b)f>>x;}if(i!=type)continue;Core C(B,7-n,n==4?13:17,i);C.run(begin,end);break;}
}
