// Count exactly the missing permutations rescued by inserting ANY symbol
// in ANY gap. For prefix endpoint e and suffix latest start l around x,
// insertion works iff e<=p<=l and no existing x lies in [e,l).
#include<bits/stdc++.h>
using namespace std;constexpr int N=11,M=1<<N,MAX=128;using U=uint32_t;using I=int64_t;
struct DP{U D[M][MAX];uint8_t nz[M][MAX],ns[M],nxt[MAX][N];int L;
 void calc(vector<int> const&w){L=w.size();memset(D,0,sizeof(D));memset(ns,0,sizeof(ns));fill(nxt[L],nxt[L]+N,L+1);fill(nxt[L+1],nxt[L+1]+N,L+1);
  for(int p=L-1;p>=0;p--){memcpy(nxt[p],nxt[p+1],N);nxt[p][w[p]]=p+1;}D[0][0]=1;nz[0][0]=0;ns[0]=1;
  for(int m=1;m<M;m++)for(int q=m;q;q&=q-1){int x=__builtin_ctz(q),pr=m^(1<<x);for(int j=0;j<ns[pr];j++){int p=nz[pr][j],z=nxt[p][x];if(!D[m][z])nz[m][ns[m]++]=z;D[m][z]+=D[pr][p];}}
 }
 U missing(){return D[M-1][L+1];}
}F,R;
I rescue[N][MAX];
U profile(vector<int>const&w){int L=w.size();F.calc(w);auto v=w;reverse(v.begin(),v.end());R.calc(v);memset(rescue,0,sizeof(rescue));
 for(int x=0;x<N;x++){int all=(M-1)^(1<<x);for(int S=all;;S=(S-1)&all){int T=all^S;
  for(int i=0;i<F.ns[S];i++){int e=F.nz[S][i];if(e>L)continue;int k=F.nxt[e][x]-1; // actual next index, or L
   for(int j=0;j<R.ns[T];j++){int r=R.nz[T][j],l=L-r;if(l<e||l>k)continue;I z=I(F.D[S][e])*R.D[T][r];rescue[x][e]+=z;rescue[x][l+1]-=z;}
  }
  if(!S)break;}
  I q=0;for(int p=0;p<=L;p++){q+=rescue[x][p];assert(q>=0&&q<=F.missing());rescue[x][p]=q;}
 }return F.missing();}
string canonical(vector<int>const&w){auto f=[](vector<int>v){int p[N];fill(p,p+N,-1);int k=0;string s;for(int x:v){if(p[x]<0)p[x]=k++;s+=char('A'+p[x]);}return s;};auto s=f(w);auto v=w;reverse(v.begin(),v.end());return min(s,f(v));}
void save(string p,vector<int>const&w,U n){F.calc(w);assert(F.missing()==n);ofstream o(p);for(int x:w)o<<x+1<<" ";o<<"\n";}
int main(int ac,char**av){int mode=atoi(av[1]),seed=atoi(av[2]);int rounds=atoi(av[3]);ifstream f(av[4]);vector<int>w;for(int v;f>>v;)w.push_back(v-1);mt19937 rng(seed);
 auto st=chrono::steady_clock::now();F.calc(w);U best=F.missing(),cur=best;vector<int>bestW=w;cout<<"initial missing "<<best<<endl;
 if(mode==1){int L=w.size();auto t0=chrono::steady_clock::now();U miss=0;for(int rep=0;rep<100;rep++)miss=profile(w);double fast=chrono::duration<double>(chrono::steady_clock::now()-t0).count()/100;I cand[N][MAX];memcpy(cand,rescue,sizeof(rescue));long long test=0;auto t1=chrono::steady_clock::now();for(int x=0;x<N;x++)for(int p=0;p<=L;p++){auto v=w;v.insert(v.begin()+p,x);F.calc(v);assert(F.missing()==miss-cand[x][p]);test++;}double direct=chrono::duration<double>(chrono::steady_clock::now()-t1).count();cout<<"verified "<<test<<" insertions direct seconds "<<direct<<" profile seconds "<<fast<<" speedup "<<direct/fast<<endl;return 0;}
 long long evaluated=0,profiles=0;unordered_set<string>seen;seen.insert(canonical(w));int stall=0;
 for(int it=0;it<rounds;it++){
  int L=w.size();U bv=UINT_MAX;vector<int>choice;int ties=0;vector<int>positions(L);iota(positions.begin(),positions.end(),0);shuffle(positions.begin(),positions.end(),rng);
  // Mode 0 all deletion positions, mode 2 sampled 20 positions/round.
  if(mode==2&&positions.size()>20)positions.resize(20);
  for(int d:positions){
   if(d>0&&w[d]==w[d-1])continue;
   auto base=w;base.erase(base.begin()+d);U m=profile(base);profiles++;
   for(int x=0;x<N;x++)for(int p=0;p<L;p++){
    // Consecutive duplicates are never useful in a minimal universal word.
    if((p&&base[p-1]==x)||(p<(int)base.size()&&base[p]==x))continue;
    if(x==w[d]&&p==d)continue;U n=m-rescue[x][p];evaluated++;
    if(n>bv)continue;auto v=base;v.insert(v.begin()+p,x);auto key=canonical(v);if(seen.count(key))continue;
    if(n<bv||rng()%++ties==0){choice=move(v);if(n<bv){bv=n;ties=1;}}
   }
  }
  if(choice.empty()){cout<<"no unseen move"<<endl;break;}
  w=move(choice);cur=bv;seen.insert(canonical(w));F.calc(w);assert(F.missing()==cur);
  if(cur<best){best=cur;bestW=w;stall=0;cout<<"BEST "<<best<<" round "<<it<<" profiles "<<profiles<<" moves "<<evaluated<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;save("best-insertion-"+to_string(seed)+".txt",w,best);if(!best){save("answer-insertion-"+to_string(seed)+".txt",w,best);return 0;}}
  else stall++;
  if(it%10==0)cout<<"round "<<it<<" current "<<cur<<" best "<<best<<" profiles "<<profiles<<" moves "<<evaluated<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
  if(stall>25||cur>best+100){w=bestW;stall=0;}
 }cout<<"END best "<<best<<" profiles "<<profiles<<" moves "<<evaluated<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
