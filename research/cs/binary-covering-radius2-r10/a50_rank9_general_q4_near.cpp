#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using M=array<U,8>;
void setb(M&m,int x){m[x>>6]|=1ULL<<(x&63);}bool get(const M&m,int x){return m[x>>6]>>(x&63)&1;}
M inter(M a,const M&b){for(int i=0;i<8;i++)a[i]&=b[i];return a;} M sub(M a,const M&b){for(int i=0;i<8;i++)a[i]&=~b[i];return a;}
int pc(M m){int r=0;for(U z:m)r+=__builtin_popcountll(z);return r;}bool empty(M m){for(U z:m)if(z)return false;return true;}
U perm(U x,int t){if(t&1)x=((x&0x5555555555555555ULL)<<1)|((x>>1)&0x5555555555555555ULL);if(t&2)x=((x&0x3333333333333333ULL)<<2)|((x>>2)&0x3333333333333333ULL);if(t&4)x=((x&0x0f0f0f0f0f0f0f0fULL)<<4)|((x>>4)&0x0f0f0f0f0f0f0f0fULL);if(t&8)x=((x&0x00ff00ff00ff00ffULL)<<8)|((x>>8)&0x00ff00ff00ff00ffULL);if(t&16)x=((x&0x0000ffff0000ffffULL)<<16)|((x>>16)&0x0000ffff0000ffffULL);if(t&32)x=(x<<32)|(x>>32);return x;}
M shift(M d,int t){M r{};for(int i=0;i<8;i++)r[i^(t>>6)]=perm(d[i],t&63);return r;}
template<int N>void wht(int*a){for(int s=1;s<N;s*=2)for(int i=0;i<N;i+=2*s)for(int j=0;j<s;j++){int x=a[i+j],y=a[i+j+s];a[i+j]=x+y;a[i+j+s]=x-y;}}
vector<int> realize(const string&w){int cc[64];for(int i=0;i<64;i++)cc[i]=16-2*(unsigned char)w[i];wht<64>(cc);
 vector<int>cols;for(int i=0;i<64;i++){assert(cc[i]>=0&&cc[i]%64==0);for(int j=0;j<cc[i]/64;j++)cols.push_back(i);}assert(cols.size()==16);
 // Row reduction of relation rows; choose free columns as dual basis.
 unsigned r[6]={};for(int i=0;i<6;i++)for(int j=0;j<16;j++)if(cols[j]>>i&1)r[i]|=1u<<j;
 int pivot[6],k=0;for(int j=0;j<16;j++){int z=k;while(z<6&&!(r[z]>>j&1))z++;if(z==6)continue;swap(r[z],r[k]);for(int i=0;i<6;i++)if(i!=k&&(r[i]>>j&1))r[i]^=r[k];pivot[k++]=j;if(k==6)break;}assert(k==6);
 vector<unsigned>dual;for(int j=0;j<16;j++)if(find(pivot,pivot+6,j)==pivot+6){unsigned a=1u<<j;for(int i=0;i<6;i++)if(r[i]>>j&1)a|=1u<<pivot[i];dual.push_back(a);}assert(dual.size()==10);
 // all-ones is sum of all free-basis rows, so any 9 plus ones are a basis.
 vector<int>T(16);for(int j=0;j<16;j++)for(int i=0;i<9;i++)T[j]|=((dual[i]>>j)&1)<<i;
 for(int &x:T)x^=T.back();sort(T.begin(),T.end());assert(unique(T.begin(),T.end())==T.end());return T;}
using S=array<U,2>;S adj[128];long long nodes;void sb(S&m,int x){m[x>>6]|=1ULL<<(x&63);}int spc(S m){return __builtin_popcountll(m[0])+__builtin_popcountll(m[1]);}S si(S a,S b){return {a[0]&b[0],a[1]&b[1]};}
bool clique(S C,int n){nodes++;if(n==0)return true;if(spc(C)<n)return false;while(spc(C)>=n){int x=C[0]?__builtin_ctzll(C[0]):64+__builtin_ctzll(C[1]);C[x>>6]&=~(1ULL<<(x&63));if(clique(si(C,adj[x]),n-1))return true;}return false;}
map<array<int,4>,array<int,8>>memo;
array<int,8>req(array<int,4>T){
 sort(T.begin()+1,T.end());if(memo.count(T))return memo[T];array<int,8>best;best.fill(999);int num=0;
 int th[4];for(int u=1;u<4;u++){th[u]=0;for(int y=0;y<4;y++)th[u]+=__builtin_parity(u&y)?-T[y]:T[y];}
 for(int a=0;a<=34;a++)for(int b=0;b<=34-a;b++)for(int c=0;c<=34-a-b;c++){
 int B[4]={a,b,c,34-a-b-c};bool ok=true;
 for(int u=1;u<4;u++){int w=0;for(int y=0;y<4;y++)w+=__builtin_parity(u&y)?-B[y]:B[y];if(abs(w)+abs(th[u])>18||abs(w*th[u])>32){ok=false;break;}}
 if(!ok)continue;int r=0;array<int,7> rr{};
 for(int d=0;d<4;d++){int x=0,nn=0;for(int i=0;i<4;i++){x+=T[i]*B[i^d];nn+=T[i]*T[i^d]+B[i]*B[i^d];}if(x<128||(d?nn<256:(nn-50)/2<127)){ok=false;break;}r=max(r,B[d]-(x-128)/2);for(int s=0;s<=6;s++)if(x-128<=s)rr[s]=max(rr[s],B[d]);}
 if(ok){num++;best[7]=min(best[7],r);for(int s=0;s<=6;s++)best[s]=min(best[s],rr[s]);}
 }return memo[T]=best;
}
vector<int> rootshape(vector<int>&T,int u,int v,int a){vector<int>P;for(int x:T)if((__builtin_parity(x&u)+2*__builtin_parity(x&v))==a)P.push_back(x);
 // express differences in kernel basis dimension7.
 vector<int>b;bitset<512>S;S[0]=1;vector<int>Q{0};for(int x=1;x<512;x++)if(!S[x]&&!__builtin_parity(u&x)&&!__builtin_parity(v&x)){b.push_back(x);int n=Q.size();for(int i=0;i<n;i++){int y=Q[i]^x;S[y]=1;Q.push_back(y);}}
 assert(Q.size()==128);int f[512];for(int i=0;i<128;i++)f[Q[i]]=i;int x=P[0];for(int &p:P)p=f[p^x];return P;
}

S masks[128];bool used[128];long long cnodes;bool caphit;const long long CAP=20000;
S un2(S a,S b){return {a[0]|b[0],a[1]|b[1]};}
bool append(S cov,int n,int s,int lo){if(++cnodes>CAP){caphit=true;return false;}if(!n)return true;
 for(int x=lo;x<128;x++)if(!used[x]){int k=spc(si(cov,masks[x]));if(k>s)continue;used[x]=true;if(append(un2(cov,masks[x]),n-1,s-k,x+1))return true;used[x]=false;if(caphit)return false;}return false;}
bool base(S C,S cov,int n,int ext,int s){if(++cnodes>CAP){caphit=true;return false;}if(!n)return append(cov,ext,s,1);if(spc(C)<n)return false;
 while(spc(C)>=n){int x=C[0]?__builtin_ctzll(C[0]):64+__builtin_ctzll(C[1]);C[x>>6]&=~(1ULL<<(x&63));used[x]=true;if(base(si(C,adj[x]),un2(cov,masks[x]),n-1,ext,s))return true;used[x]=false;if(caphit)return false;}return false;}
bool near(int r,int s){if(r<=1)return true;if(clique(adj[0],r-1))return true;if(s<2)return false;
 int k=r-s/2;if(k<1)k=1;cnodes=0;caphit=false;fill(used,used+128,false);used[0]=true;
 bool b=base(adj[0],masks[0],k-1,r-k,s);return b||caphit;
}
int main(){ifstream f("a50-rank9-relcodes-16.bin",ios::binary);string w(64,0);int id=-1,total=0,no=0;unordered_set<int>old;{ifstream in("a50-rank9-general-q4-pack.log");string l;while(getline(in,l)){istringstream z(l);int i;if(z>>i)old.insert(i);}}long long tests=0,nod=0;auto now=chrono::steady_clock::now();
 while(f.read(w.data(),64)){id++;int c[64];for(int i=0;i<64;i++)c[i]=16-2*(unsigned char)w[i];wht<64>(c);if(c[0]>=128||*max_element(c+1,c+64)>=192||old.count(id))continue;total++;
 auto T=realize(w);int F[512]={},wt[512];for(int u=1;u<512;u++){int a=0;for(int i=0;i<16;i++)if(__builtin_parity(u&T[i]))a|=1<<i;F[u]=a;wt[u]=min(__builtin_popcount((unsigned)a),16-__builtin_popcount((unsigned)a));}
 vector<tuple<int,int,int,int,int,int>>opts;int bestm=0;
 // Find maximum root sizes and a few next-best with strong packing demand. Distinct root masks dedup.
 map<int,tuple<int,int,int,int,int,int>>OM;
 for(int u=1;u<512;u++)if(wt[u]<=6)for(int v=u+1;v<512;v++)if(wt[v]<=6&&v<(u^v)){
  int A=F[u],B=F[v];int T4[4]={16-__builtin_popcount((unsigned)(A|B)),__builtin_popcount((unsigned)(A&~B)),__builtin_popcount((unsigned)(B&~A)),__builtin_popcount((unsigned)(A&B))};
  for(int a=0;a<4;a++)if(T4[a]>=10){
   array<int,4>H;for(int i=0;i<4;i++)H[i]=T4[i^a];auto R=req(H);int r=R[7];for(int s=0;s<=6;s++)r=max(r,R[s]-s/2);int mask=((a&1)?A:(A^65535))&((a&2)?B:(B^65535));
   // rank7 kernel, if r*m>128 immediate regardless of full point shape.
   auto cand=make_tuple(r*H[0],r,H[0],u,v,a);if(!OM.count(mask)||cand>OM[mask])OM[mask]=cand;
  }
 }
 for(auto &[x,y]:OM)opts.push_back(y);sort(opts.rbegin(),opts.rend());bool found=false;int tries=0;
 for(auto [score,r,m,u,v,a]:opts){if(r<=0||score<70||tries>=8)break;tries++;tests++;
  if(r*m>128){found=true;break;}auto P=rootshape(T,u,v,a);int A=F[u],B=F[v];array<int,4>H{16-__builtin_popcount((unsigned)(A|B)),__builtin_popcount((unsigned)(A&~B)),__builtin_popcount((unsigned)(B&~A)),__builtin_popcount((unsigned)(A&B))};array<int,4>HH;for(int i=0;i<4;i++)HH[i]=H[i^a];auto R=req(HH);bool dis[128]={};for(int x:P)for(int y:P)dis[x^y]=true;
  for(int x=0;x<128;x++){adj[x]={};for(int y=0;y<128;y++)if(!dis[x^y])sb(adj[x],y);}
  for(int x=0;x<128;x++){masks[x]={};for(int y:P)sb(masks[x],x^y);}
 nodes=0;if(!clique(adj[0],r-1)){nod+=nodes;found=true;break;}nod+=nodes;
 for(int s=0;s<=6;s+=2){if(R[s]<=r)continue;if(!near(R[s],s)){found=true;break;}}if(found)break;
 }
 no+=found;if(found)cout<<id<<" NO tries "<<tries<<" score "<<(opts.empty()?0:get<0>(opts[0]))<<endl;
 if(total%1000==0)cerr<<"total "<<total<<" no "<<no<<" tests "<<tests<<" nodes "<<nod<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 }
 cerr<<"FINAL "<<total<<" no "<<no<<" tests "<<tests<<" nodes "<<nod<<" types "<<memo.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
}
