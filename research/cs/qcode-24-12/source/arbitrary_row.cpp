#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
const U mask=(1ULL<<24)-1;const int E=2557;
inline U sw(U x){return (x>>24)|((x&mask)<<24);}
inline int sp(U a,U b){return __builtin_parityll(a&sw(b));}
inline int wt(U x){return __builtin_popcountll((x|(x>>24))&mask);}
array<U,12> S,bestS;vector<U> err;int syn[E];
int score(){int cnt[4096]={},s=0;for(int i=0;i<E;i++)s+=cnt[syn[i]]++;return s;}
void rebuild(){for(int e=0;e<E;e++){syn[e]=0;for(int j=0;j<12;j++)syn[e]|=sp(S[j],err[e])<<j;}}
bool ins(U v,U*b){while(v){int j=63-__builtin_clzll(v);if(!b[j]){b[j]=v;return true;}v^=b[j];}return false;}
bool independent(U v,U*b){while(v){int j=63-__builtin_clzll(v);if(!b[j])return true;v^=b[j];}return false;}
vector<U> get_complement(int i,U *span){U eq[48]={},all[48]={};fill(span,span+48,0);for(int j=0;j<12;j++)if(j!=i){assert(ins(sw(S[j]),eq));assert(ins(S[j],span));}copy(span,span+48,all);vector<U> vs;for(int k=0;k<48;k++)if(!eq[k]){U v=1ULL<<k;for(int j=0;j<48;j++)if(eq[j]&&__builtin_parityll(eq[j]&v))v^=1ULL<<j;if(ins(v,all))vs.push_back(v);}assert(vs.size()==26);return vs;}
vector<U> fixed_words(int i){vector<U> v{0};for(int j=0;j<12;j++)if(j!=i){size_t n=v.size();for(size_t k=0;k<n;k++)v.push_back(v[k]^S[j]);}return v;}
int best_row(int i,int d,mt19937_64&rng,vector<int>&F,bool perturb=false){
 U span[48];auto vs=get_complement(i,span);shuffle(vs.begin(),vs.end(),rng);for(int z=0;z<64;z++){int a=rng()%26,b=rng()%26;if(a!=b)vs[a]^=vs[b];}
 int D=1<<d;F.assign(D,0);int head[4096],next[E];fill(head,head+4096,-1);U base=S[i],bs=sw(base),q[26];for(int j=0;j<d;j++)q[j]=sw(vs[j]);int nn=0;
 for(int e=0;e<E;e++){int k=syn[e]&~(1<<i);for(int f=head[k];f>=0;f=next[f]){U de=err[e]^err[f];int v=0;for(int j=0;j<d;j++)v|=__builtin_parityll(de&q[j])<<j;int c=__builtin_parityll(de&bs);F[v]+=c?-1:1;nn++;}next[e]=head[k];head[k]=e;}
 F[0]+=nn;for(int st=1;st<D;st*=2)for(int a=0;a<D;a+=2*st)for(int b=0;b<st;b++){int x=F[a+b],y=F[a+b+st];F[a+b]=x+y;F[a+b+st]=x-y;}
 auto words=fixed_words(i);int selected=-1;U row=0;for(int tries=0;tries<64;tries++){int r=0;if(perturb){r=rng()%D;}else{int mn=*min_element(F.begin(),F.end());int cnt=0;for(int a=0;a<D;a++)if(F[a]==mn&&rng()%(++cnt)==0)r=a;}
 U v=base;for(int j=0;j<d;j++)if(r>>j&1)v^=vs[j];if(!independent(v,span)){F[r]=INT_MAX;continue;}bool pure=true;for(U u:words)if(wt(u^v)<5){pure=false;break;}if(!pure){F[r]=INT_MAX;continue;}selected=r;row=v;break;}
 if(selected<0)return score();
 S[i]=row;for(int e=0;e<E;e++)syn[e]=(syn[e]&~(1<<i))|(sp(row,err[e])<<i);
 int s=score();assert(F[selected]%2==0&&s==F[selected]/2);return s;
}
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int main(int argc,char**argv){int d=atoi(argv[1]);double budget=atof(argv[2]);int seed=atoi(argv[3]);ifstream in(argv[4]);for(auto&x:S)in>>hex>>x;for(int i=0;i<12;i++)for(int j=0;j<i;j++)assert(!sp(S[i],S[j]));for(U x:S)assert(x);err.push_back(0);U single[24][4];for(int j=0;j<24;j++){single[j][1]=1ULL<<j;single[j][2]=1ULL<<(24+j);single[j][3]=single[j][1]^single[j][2];for(int a=1;a<4;a++)err.push_back(single[j][a]);}for(int i=0;i<24;i++)for(int j=i+1;j<24;j++)for(int a=1;a<4;a++)for(int b=1;b<4;b++)err.push_back(single[i][a]^single[j][b]);assert(err.size()==E);rebuild();int best=score(),cur=best;bestS=S;mt19937_64 rng(seed);vector<int>F;array<int,12>order; iota(order.begin(),order.end(),0);double st=now();uint64_t sweeps=0,moves=0;int stale=0;auto announce=[&](){cerr<<"best "<<best<<" sweeps "<<sweeps<<" moves "<<moves<<" elapsed "<<now()-st<<endl;ofstream f("qcode24/experiments/arbitrary-best-"+to_string(d)+"-"+to_string(seed)+".txt");f<<hex;for(auto x:bestS)f<<x<<endl;};announce();while(now()-st<budget){shuffle(order.begin(),order.end(),rng);int before=cur;for(int i:order){cur=best_row(i,d,rng,F);moves++;if(cur<best){best=cur;bestS=S;announce();if(!best){cout<<"FOUND"<<endl;return 0;}}if(now()-st>=budget)break;}sweeps++;if(cur>=before)stale++;else stale=0;if(stale>=2){if(rng()%4==0){S=bestS;rebuild();cur=best;}int k=1+rng()%3;for(int j=0;j<k;j++)cur=best_row(rng()%12,min(d,12),rng,F,true);stale=0;}if(sweeps%100==0)cerr<<"progress "<<sweeps<<" best "<<best<<" moves/s "<<moves/(now()-st)<<endl;}cout<<"DONE d="<<d<<" seed="<<seed<<" best="<<best<<" moves="<<moves<<" sweeps="<<sweeps<<endl;}
