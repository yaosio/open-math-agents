// Count candidate four-insertion completions after fixing a first deletion,
// retaining the original six missing permutations and six concrete extra
// witnesses. Shared automaton progression, packed suffix lower bounds:
// each requested permutation's suffix must be repairable within budget.
// Counts are upper bounds on complete candidates, not universality claims.
#define main repair_witness_main
#include "repair_witness_lib.cpp"
#undef main
using U=uint64_t;struct K{U s;uint16_t t;bool operator==(K const&o)const{return s==o.s&&t==o.t;}};struct H{size_t operator()(K const&k)const{return k.s*0x9e3779b97f4a7c15ULL+k.t*0xbf58476d1ce4e5b9ULL;}};
vector<array<int,11>>ORIG;vector<Key> origkeys;
struct Counter{
 vector<int>w;vector<array<int,11>>P;int L,NM;U goal=0,guard=0,thres[128][6]{};uint16_t A[6][11][1024]{};unordered_map<K,U,H>memo;long long calls=0;
 void init(vector<int>v,vector<Key>G){w=move(v);L=w.size();NM=G.size();assert(NM<=12);P.clear();memo.clear();calls=0;goal=guard=0;
  for(int i=0;i<NM;i++){array<int,11>p;for(int j=0;j<11;j++)p[j]=(G[i]>>(4*j))&15;P.push_back(p);goal|=11ULL<<(5*i);guard|=16ULL<<(5*i);}
  memset(thres,0,sizeof(thres));
  for(int i=0;i<NM;i++){int d[128][12]{};for(int k=0;k<=11;k++)d[L][k]=11-k;for(int p=L-1;p>=0;p--)for(int k=10;k>=0;k--){d[p][k]=d[p+1][k];if(w[p]==P[i][k])d[p][k]=min(d[p][k],d[p+1][k+1]);d[p][k]=min(d[p][k],1+d[p][k+1]);}
   for(int p=0;p<=L;p++)for(int r=0;r<=5;r++){int k=0;while(d[p][k]>r)k++;thres[p][r]|=U(k)<<(5*i);}
  }
  for(int j=0;j<(NM+1)/2;j++)for(int x=0;x<11;x++)for(int s=0;s<1024;s++){int z=s;for(int k=0;k<2;k++){int i=2*j+k,p=(s>>(5*k))&31;if(i<NM&&p<11&&P[i][p]==x)z+=1<<(5*k);}A[j][x][s]=z;}
 }
 U advance(U s,int x){U r=0;for(int j=0;j<(NM+1)/2;j++)r|=U(A[j][x][(s>>(10*j))&1023])<<(10*j);return r;}
 U choose(int n,int k){U z=1;for(int i=1;i<=k;i++)z=z*(n-i+1)/i;return z;}
 U p11(int r){U z=1;while(r--)z*=11;return z;}
 U count(int p,U s,int r){
  if((((s|guard)-thres[p][r])&guard)!=guard)return 0; // packed no-borrow test
  if(s==goal)return choose(L-p+r,r)*p11(r);
  if(!r)return 1; // all suffixes already embeddable by lower bound
  K key{s,uint16_t(p*8+r)};auto it=memo.find(key);if(it!=memo.end())return it->second;calls++;
  U z=0;if(p<L)z=count(p+1,advance(s,w[p]),r);
  int non=0;for(int a=0;a<11;a++){U q=advance(s,a);if(q==s)non++;else z+=count(p,q,r-1);}if(non)z+=U(non)*count(p,s,r-1);
  memo[key]=z;return z;
 }
}C;
int main(int ac,char**av){ifstream f(av[1]);vector<int>w;for(int x;f>>x;)w.push_back(x-1);ifstream h(av[2]);for(string s;h>>s;){Key k=0;for(int i=0;i<11;i++)k|=Key(s[i]-'A')<<(4*i);origkeys.push_back(k);}
 int r=atoi(av[3]);seed(w);auto t=chrono::steady_clock::now();U total=0,minq=ULLONG_MAX;int zero=0;for(int j=0;j<(int)w.size();j++){auto v=w;v.erase(v.begin()+j);auto G=origkeys;
  for(Key k:WIT[j])if(find(G.begin(),G.end(),k)==G.end()){G.push_back(k);if(G.size()==12)break;}
  C.init(v,G);U n=C.count(0,0,r);total+=n;minq=min(minq,n);zero+=!n;
  cout<<"j "<<j<<" witnesses "<<G.size()<<" upper candidate paths "<<n<<" states "<<C.memo.size()<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }cout<<"END total "<<total<<" minimum "<<minq<<" zero "<<zero<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
