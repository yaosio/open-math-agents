// Exhaustive occupancy count by largest-slice symmetry orbit and compatible-layer join.
#define main oldmain
#define dfs olddfs
#include "full33_layer_path_count.cpp"
#undef main
#undef dfs
using W=__uint128_t;using V=uint32_t;
struct Layer{V q,deg2,deg1;array<uint8_t,36> count;};vector<Layer>Lyr[2][13];
W A81[81];int D81[81][81];vector<array<int,27>> sym;
int low(W q){uint64_t x=q;return x?__builtin_ctzll(x):64+__builtin_ctzll((uint64_t)(q>>64));}
int pc(W q){return __builtin_popcountll((uint64_t)q)+__builtin_popcountll((uint64_t)(q>>64));}
Layer makeL(V q){Layer a{};a.q=q;for(int i=0;i<27;i++)if(q>>i&1){int d=pop(q&adj[i]);if(d==2)a.deg2|=1u<<i;if(d==1)a.deg1|=1u<<i;for(int j=0;j<3;j++){a.count[3*j+F[i][j]]++;int k=(j+1)%3,l=(j+2)%3;a.count[9+9*j+3*F[i][k]+F[i][l]]++;}}return a;}
void gen(V q,V rem,int k){if(k>=6){auto a=makeL(q);Lyr[0][k].push_back(a);if(!(q&1)&&pop(q&adj[0])<=4&&cnt[0][0]<=5&&cnt[1][0]<=5&&cnt[2][0]<=5)Lyr[1][k].push_back(a);}
 if(k==12||k+pop(rem)<6)return;while(rem){V b=rem&-rem;rem-=b;int i=__builtin_ctz(b);bool ok=true;for(int c=0;c<3;c++)if(cnt[c][F[i][c]]==6)ok=false;if(!ok)continue;V nn=q&adj[i];if(pop(nn)>2)continue;for(V p=nn;p;p&=p-1)if(deg[__builtin_ctz(p)]>=2)ok=false;if(!ok)continue;deg[i]=pop(nn);for(V p=nn;p;p&=p-1)deg[__builtin_ctz(p)]++;for(int c=0;c<3;c++)cnt[c][F[i][c]]++;if(cycles(q|b))gen(q|b,rem,k+1);for(int c=0;c<3;c++)cnt[c][F[i][c]]--;for(V p=nn;p;p&=p-1)deg[__builtin_ctz(p)]--;deg[i]=0;}}
bool valid(W q){
 W r=q;while(r){int s=low(r);W comp=W(1)<<s,front=comp;int u=s;bool cyc=true;while(front){int i=low(front);front&=front-1;W n=A81[i]&q;int d=pc(n);if(d>2)return false;if(d<2){cyc=false;u=i;}W add=n&~comp;comp|=add;front|=add;}int len=pc(comp);if(cyc&&len%3)return false;
 int seq[81],k=0;W seen=0;while(!(seen&(W(1)<<u))){seq[k++]=u;seen|=W(1)<<u;W n=A81[u]&q&~seen;if(!n)break;u=low(n);}if(k!=len)return false;
 for(int a=0;a<k;a++)for(int b=a+3;b<k;b+=3)if(D81[seq[a]][seq[b]]<=2)return false;r&=~comp;}return true;}
bool pairOk(const Layer&a,const Layer&b,int ia,int ib){
 V both=a.q&b.q;if(both&(a.deg2|b.deg2))return false;
 for(V r=both;r;r&=r-1)if(adj[__builtin_ctz(r)]&both)return false; // four-cycle
 // Any 3D line of tail through positions in two layers still permits <=3 full fibers,
 // so constraints involving the third layer are handled at join.
 for(int i=9;i<36;i++){int lim=6-((i-9)%9==0);if(a.count[i]+b.count[i]>lim)return false;}
 return valid((W(a.q)<<(27*ia))|(W(b.q)<<(27*ib)));}
bool join(const Layer&a,const Layer&b,const Layer&c,int ia,int ib,int ic){
 V all=a.q&b.q&c.q;if(all&(a.deg1|a.deg2|b.deg1|b.deg2|c.deg1|c.deg2))return false;
 if((b.q&c.q)&(b.deg2|c.deg2))return false;
 for(int i=0;i<36;i++){int lim=i<9?12:6-((i-9)%9==0);if(a.count[i]+b.count[i]+c.count[i]>lim)return false;}
 W q=(W(a.q)<<(27*ia))|(W(b.q)<<(27*ib))|(W(c.q)<<(27*ic));
 if(pc(q&A81[0])>4)return false; for(int i=1;i<81;i++){int d=pc(q&A81[i]);if(q>>i&1){if(d>2-(D81[0][i]==1))return false;}else if(d>7)return false;}
 // Three fixed coordinates including root (one free coordinate) allow 8 words, so at most two full fibers.
 for(int j=0;j<4;j++){int stride=1;for(int i=0;i<j;i++)stride*=3; if(pc(q&((W(1)<<stride)|(W(1)<<(2*stride))))>2)return false;}
 return valid(q);
}
V trans(V q,const array<int,27>&m){V r=0;while(q){int i=__builtin_ctz(q);q&=q-1;r|=1u<<m[i];}return r;}
int main(int argc,char**argv){int target=argc>1?atoi(argv[1]):32;int minsz=target-24;int only=argc>2?atoi(argv[2]):-1;auto start=chrono::steady_clock::now();for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)F[i][j]=x%3,x/=3;}
for(int i=0;i<27;i++)for(int j=0;j<27;j++){int d=0;for(int c=0;c<3;c++)d+=F[i][c]!=F[j][c];D[i][j]=d;if(d==1)adj[i]|=1u<<j;}
for(int i=0;i<81;i++)for(int j=0;j<81;j++){D81[i][j]=D[i%27][j%27]+(i/27!=j/27);if(D81[i][j]==1)A81[i]|=W(1)<<j;}
array<int,3> p={0,1,2};do{for(int f=0;f<8;f++){array<int,27> m;for(int i=0;i<27;i++){int j=0;for(int k=0;k<3;k++)j=j*3+F[i][p[k]]*((f>>k&1)?2:1)%3;m[i]=j;}sym.push_back(m);}}while(next_permutation(p.begin(),p.end()));gen(0,(1u<<27)-1,0);
uint64_t total=0;ofstream output("/tmp/a373-full"+to_string(target)+"-layer-join-bitset-reps.txt");
for(int n0=minsz;n0<=12;n0++)for(int n1=minsz;n1<=12;n1++){int n2=target-n0-n1;if(n2<minsz||n2>12)continue;if(only>=0&&n0*10000+n1*100+n2!=only)continue;int n[3]={n0,n1,n2},ia=max_element(n,n+3)-n,ib=(ia+1)%3,ic=(ia+2)%3;
 auto &AA=Lyr[ia==0][n[ia]],&BB=Lyr[ib==0][n[ib]],&CC=Lyr[ic==0][n[ic]];
 if(BB.size()>CC.size())swap(ib,ic); // references recomputed below
 auto &B=Lyr[ib==0][n[ib]],&C=Lyr[ic==0][n[ic]];
 uint64_t count=0,checks=0,reps=0,pairs=0;for(auto&a:AA){set<V> orbit;for(auto&m:sym)orbit.insert(trans(a.q,m));if(a.q!=*orbit.begin())continue;reps++;
 vector<const Layer*> b,c;for(auto&x:B)if(pairOk(a,x,ia,ib))b.push_back(&x);if(b.empty())continue;for(auto&x:C)if(pairOk(a,x,ia,ic))c.push_back(&x);pairs+=b.size()+c.size();if(c.empty())continue;
 int words=(c.size()+63)/64;using U64=uint64_t;vector<vector<U64>> occ(27,vector<U64>(words)),d2(27,vector<U64>(words)),d1(27,vector<U64>(words));
 vector<vector<vector<U64>>> over(36,vector<vector<U64>>(7,vector<U64>(words)));int mx[36]={};
 for(int j=0;j<(int)c.size();j++){auto y=c[j];U64 bit=U64(1)<<(j%64);int k=j/64;
 for(V q=y->q;q;q&=q-1)occ[__builtin_ctz(q)][k]|=bit;
 for(V q=y->deg2;q;q&=q-1)d2[__builtin_ctz(q)][k]|=bit;
 for(V q=y->deg1|y->deg2;q;q&=q-1)d1[__builtin_ctz(q)][k]|=bit;
 for(int i=0;i<36;i++){mx[i]=max(mx[i],int(y->count[i]));for(int v=0;v<y->count[i]&&v<7;v++)over[i][v][k]|=bit;}
 }
 for(auto x:b){vector<const vector<U64>*> forbid;bool ok=true;
 for(V q=x->deg2;q;q&=q-1)forbid.push_back(&occ[__builtin_ctz(q)]);
 for(V q=x->q;q;q&=q-1)forbid.push_back(&d2[__builtin_ctz(q)]);
 V both=a.q&x->q;for(V q=both&(a.deg1|a.deg2|x->deg1|x->deg2);q;q&=q-1)forbid.push_back(&occ[__builtin_ctz(q)]);
 for(V q=both;q;q&=q-1)forbid.push_back(&d1[__builtin_ctz(q)]);
 for(int i=0;i<36;i++){int lim=(i<9?12:6-((i-9)%9==0))-a.count[i]-x->count[i];if(lim<0){ok=false;break;}if(lim<mx[i])forbid.push_back(&over[i][lim]);}if(!ok)continue;
 for(int k=0;k<words;k++){U64 bad=0;for(auto p:forbid){bad|=(*p)[k];if(bad==~U64(0))break;}U64 good=~bad;if(k==words-1&&c.size()%64)good&=(U64(1)<<(c.size()%64))-1;while(good){int j=64*k+__builtin_ctzll(good);good&=good-1;auto y=c[j];checks++;if(join(a,*x,*y,ia,ib,ic)){count+=orbit.size();V masks[3];masks[ia]=a.q;masks[ib]=x->q;masks[ic]=y->q;output<<masks[0]<<" "<<masks[1]<<" "<<masks[2]<<" "<<orbit.size()<<"\n";}}}
 }

 }total+=count;cout<<n0<<","<<n1<<","<<n2<<" reps "<<reps<<" pairs "<<pairs<<" checks "<<checks<<" count "<<count<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }cout<<"TOTAL "<<total<<endl;}
