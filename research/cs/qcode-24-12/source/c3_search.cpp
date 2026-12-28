#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
const U M=(1ULL<<24)-1;const int E=2557;
inline U sw(U x){return (x>>24)|((x&M)<<24);}
inline int sp(U a,U b){return __builtin_parityll(a&sw(b));}
inline int wt(U x){return __builtin_popcountll((x|(x>>24))&M);}
const U L=0x249249ULL|(0x249249ULL<<24), H=L<<2;
inline U rot(U x){return ((x&~H)<<1)|((x&H)>>2);}
inline U proj(U x){return x^rot(x);}
int r0,R,DIM;vector<U>fixedS,G,bestG,err;int syn[E];
bool ins(U v,U*b){while(v){int j=63-__builtin_clzll(v);if(!b[j]){b[j]=v;return true;}v^=b[j];}return false;}
vector<U> all_rows(){auto s=fixedS;for(U g:G){s.push_back(g);s.push_back(rot(g));}return s;}
int score(){int cnt[4096]={},s=0;for(int i=0;i<E;i++)s+=cnt[syn[i]]++;return s;}
void rebuild(){auto S=all_rows();for(int e=0;e<E;e++){syn[e]=0;for(int j=0;j<(int)S.size();j++)syn[e]|=sp(S[j],err[e])<<j;}}
vector<U> complement(int skip,U *span){
 U eq[48]={},all[48]={};fill(span,span+48,0);
 for(U x:fixedS)assert(ins(x,span));
 for(int j=0;j<(int)G.size();j++)if(j!=skip){assert(ins(G[j],span));assert(ins(rot(G[j]),span));ins(sw(G[j]),eq);ins(sw(rot(G[j])),eq);}
 // Nontrivial component consists of even parity on each triple of each bit stream.
 for(int j=0;j<48;j+=3)ins(7ULL<<j,eq);
 copy(span,span+48,all);
 vector<U> basis;
 for(int k=0;k<48;k++)if(!eq[k]){U v=1ULL<<k;for(int j=0;j<48;j++)if(eq[j]&&__builtin_parityll(eq[j]&v))v^=1ULL<<j;if(ins(v,all))basis.push_back(v);}
 return basis;
}
bool valid(U v,U*span,const vector<U>&words){
 if(sp(v,rot(v)))return false;U b[48];copy(span,span+48,b);if(!ins(v,b)||!ins(rot(v),b))return false;
 for(U u:words)if(wt(u^v)<9||wt(u^rot(v))<9||wt(u^v^rot(v))<9)return false;
 return true;
}
vector<U> fixed_words(int skip){
 vector<U>v{0};for(U x:fixedS){size_t n=v.size();for(size_t k=0;k<n;k++)v.push_back(v[k]^x);}
 for(int j=0;j<(int)G.size();j++)if(j!=skip)for(U x:{G[j],rot(G[j])}){size_t n=v.size();for(size_t k=0;k<n;k++)v.push_back(v[k]^x);}
 return v;
}
void random_append(mt19937_64&rng){U span[48];auto vs=complement(-1,span);auto words=fixed_words(-1);for(int t=0;t<100000;t++){U v=0;for(U b:vs)if(rng()&1)v^=b;if(valid(v,span,words)){G.push_back(v);return;}}abort();}
int best_row(int i,int d,mt19937_64&rng,vector<int>&F,bool perturb=false){
 U span[48];auto vs=complement(i,span);shuffle(vs.begin(),vs.end(),rng);for(int z=0;z<64;z++){int a=rng()%vs.size(),b=rng()%vs.size();if(a!=b)vs[a]^=vs[b];}
 d=min(d,(int)vs.size());int D=1<<d;F.assign(D,0);int head[4096],next[E];fill(head,head+4096,-1);U base=G[i],bs=sw(base),br=sw(rot(base)),q[32],qr[32];for(int j=0;j<d;j++){q[j]=sw(vs[j]);qr[j]=sw(rot(vs[j]));}
 int ix=r0+2*i,ms=3<<ix,nn=0;
 for(int e=0;e<E;e++){int k=syn[e]&~ms;for(int f=head[k];f>=0;f=next[f]){U de=err[e]^err[f];int v=0,w=0;for(int j=0;j<d;j++){v|=__builtin_parityll(de&q[j])<<j;w|=__builtin_parityll(de&qr[j])<<j;}int a=__builtin_parityll(de&bs)?-1:1,b=__builtin_parityll(de&br)?-1:1;F[v]+=a;F[w]+=b;F[v^w]+=a*b;nn++;}next[e]=head[k];head[k]=e;}
 F[0]+=nn;for(int st=1;st<D;st*=2)for(int a=0;a<D;a+=2*st)for(int b=0;b<st;b++){int x=F[a+b],y=F[a+b+st];F[a+b]=x+y;F[a+b+st]=x-y;}
 auto words=fixed_words(i);int selected=-1;U row=0;for(int tries=0;tries<128;tries++){int r=0;if(perturb){r=rng()%D;}else{int mn=*min_element(F.begin(),F.end());int cnt=0;for(int a=0;a<D;a++)if(F[a]==mn&&rng()%(++cnt)==0)r=a;}U v=base;for(int j=0;j<d;j++)if(r>>j&1)v^=vs[j];if(!valid(v,span,words)){F[r]=INT_MAX;continue;}selected=r;row=v;break;}
 if(selected<0)return score();G[i]=row;for(int e=0;e<E;e++)syn[e]=(syn[e]&~ms)|(sp(row,err[e])<<ix)|(sp(rot(row),err[e])<<(ix+1));int s=score();assert(F[selected]==4*s);return s;
}
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int main(int argc,char**argv){r0=atoi(argv[1]);DIM=atoi(argv[2]);double budget=atof(argv[3]);int seed=atoi(argv[4]);mt19937_64 rng(seed);assert(r0==2||r0==4);if(r0==2)fixedS={M,M<<24};else{ // rank 4 fixedS subspace: first two full support; extra two random commuting fixedS patterns, full local projection automatically.
 fixedS={M,M<<24};U span[48]={};for(U u:fixedS)ins(u,span);
 while(fixedS.size()<4){U v=0;for(int j=0;j<8;j++){int x=rng()%4;if(x&1)v^=7ULL<<(3*j);if(x&2)v^=7ULL<<(24+3*j);}bool ok=true;for(U u:fixedS)if(sp(u,v))ok=false;auto words=fixed_words(-1);for(U u:words)if(wt(u^v)<9)ok=false;if(ok&&ins(v,span))fixedS.push_back(v);}
 }R=(12-r0)/2;for(int j=0;j<R;j++)random_append(rng);
 err.push_back(0);U single[24][4];for(int j=0;j<24;j++){single[j][1]=1ULL<<j;single[j][2]=1ULL<<(24+j);single[j][3]=single[j][1]^single[j][2];for(int a=1;a<4;a++)err.push_back(single[j][a]);}for(int i=0;i<24;i++)for(int j=i+1;j<24;j++)for(int a=1;a<4;a++)for(int b=1;b<4;b++)err.push_back(single[i][a]^single[j][b]);assert(err.size()==E);rebuild();int best=score(),cur=best;bestG=G;vector<int>F,order(R);iota(order.begin(),order.end(),0);double st=now();uint64_t sweeps=0,moves=0;int stale=0;auto announce=[&](){cerr<<"best "<<best<<" sweeps "<<sweeps<<" moves "<<moves<<" elapsed "<<now()-st<<endl;ofstream f("qcode24/experiments/c3-best-"+to_string(r0)+"-"+to_string(seed)+".txt");f<<hex;for(auto x:all_rows())f<<x<<endl;};announce();while(now()-st<budget){shuffle(order.begin(),order.end(),rng);int before=cur;for(int i:order){cur=best_row(i,DIM,rng,F);moves++;if(cur<best){best=cur;bestG=G;announce();if(!best){cout<<"FOUND"<<endl;return 0;}}if(now()-st>=budget)break;}sweeps++;if(cur>=before)stale++;else stale=0;if(stale>=2){if(rng()%4==0){G=bestG;rebuild();cur=best;}int k=1+rng()%2;for(int j=0;j<k;j++)cur=best_row(rng()%R,min(DIM,12),rng,F,true);stale=0;}if(sweeps%100==0)cerr<<"progress "<<sweeps<<" best "<<best<<" moves/s "<<moves/(now()-st)<<endl;}cout<<"DONE rank0="<<r0<<" dim="<<DIM<<" seed="<<seed<<" best="<<best<<" moves="<<moves<<" sweeps="<<sweeps<<endl;}
