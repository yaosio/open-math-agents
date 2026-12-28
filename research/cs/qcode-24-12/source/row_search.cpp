#include<bits/stdc++.h>
using namespace std;
using U=uint32_t;
const int D=4096, E=2557;
int mul[4][4],sq[4],tr[4]={0,0,1,1};
uint8_t *dots;int fp[4][D];
struct Code{
 vector<U> errors; U cols[24];
 vector<int> h,t; 
 Code(vector<string> G){
  for(int j=0;j<24;j++){cols[j]=0;for(int i=0;i<12;i++)cols[j]|=U(sq[G[i][j]-'0'])<<(2*i);}
  auto scalar=[](U x,int a){U z=0;for(int i=0;i<12;i++)z|=U(mul[a][(x>>(2*i))&3])<<(2*i);return z;};
  U ss[24][4];for(int j=0;j<24;j++)for(int a=1;a<=3;a++)ss[j][a]=scalar(cols[j],a);
  errors.push_back(0);
  for(int j=0;j<24;j++)for(int a=1;a<=3;a++)errors.push_back(ss[j][a]);
  for(int i=0;i<24;i++)for(int j=i+1;j<24;j++)for(int a=1;a<=3;a++)for(int b=1;b<=3;b++)errors.push_back(ss[i][a]^ss[j][b]);
  assert(errors.size()==E);unordered_set<U> s(errors.begin(),errors.end());assert(s.size()==E);
  for(U x:errors){h.push_back(x&4095);t.push_back(x>>12);}
 }
 int row(int i,int a,int e){return ((h[e]>>(2*i))&3)^dots[a*D+t[e]];}
 int eval(const array<int,6>& A){int cnt[D]={};int out=0;for(int e=0;e<E;e++){int s=0;for(int i=0;i<6;i++)s|=row(i,A[i],e)<<(2*i);out+=cnt[s]++;}return out;}
 void partial(const array<int,6>& A,int i,int* key){for(int e=0;e<E;e++){int s=0,b=0;for(int j=0;j<6;j++)if(i!=j){s|=row(j,A[j],e)<<(2*b);b++;}key[e]=s;}}
 void score(const array<int,6>& A,int i,int* F){
  int key[E],head[1024],next[E];fill(head,head+1024,-1);partial(A,i,key);fill(F,F+D,0);int n=0;
  for(int e=0;e<E;e++){int k=key[e];for(int q=head[k];q>=0;q=next[q]){int v=t[e]^t[q],c=((h[e]^h[q])>>(2*i))&3;n++;for(int a=1;a<4;a++)F[fp[a][v]]+=tr[mul[a][c]]?-1:1;}next[e]=head[k];head[k]=e;}
  F[0]+=n;
  for(int step=1;step<D;step*=2)for(int b=0;b<D;b+=2*step)for(int j=0;j<step;j++){int x=F[b+j],y=F[b+j+step];F[b+j]=x+y;F[b+j+step]=x-y;}
  for(int r=0;r<D;r++){assert(F[r]>=0&&F[r]%4==0);F[r]/=4;}
 }
 int direct(int i,int a,const int* key){int cnt[D]={};int out=0;for(int e=0;e<E;e++){int s=key[e]|(row(i,a,e)<<10);out+=cnt[s]++;}return out;}
};
void init(){
 for(int a=0;a<4;a++)for(int b=0;b<4;b++){int z=0;if(b&1)z^=a;if(b&2)z^=((a<<1)^((a&2)?7:0))&3;mul[a][b]=z;}for(int a=0;a<4;a++)sq[a]=mul[a][a];
 dots=new uint8_t[D*D];
 for(int a=0;a<D;a++)for(int b=0;b<D;b++){int s=0;for(int j=0;j<6;j++)s^=mul[(a>>(2*j))&3][(b>>(2*j))&3];dots[a*D+b]=s;}
 for(int a=1;a<4;a++)for(int v=0;v<D;v++){int s=0;for(int j=0;j<6;j++){int x=mul[a][(v>>(2*j))&3];s|=(tr[x]|(tr[mul[x][2]]<<1))<<(2*j);}fp[a][v]=s;}
}
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int main(int argc,char**argv){
 int wanted=atoi(argv[1]);double budget=atof(argv[2]);int seed=argc>3?atoi(argv[3]):123;init();ifstream in("qcode24/experiments/parent-candidates.txt");int id,type,a8;vector<string> G;
 while(in>>id>>type>>a8){vector<string> g(12);for(auto&x:g)in>>x;if(id==wanted){G=g;break;}}
 assert(G.size()==12);Code C(G);mt19937 rng(seed);array<int,6>A,bestA;for(auto&x:A)x=rng()%D;
 int F[D],key[E];C.partial(A,0,key);double t0=now();C.score(A,0,F);double t1=now();int mx=0;for(int j=0;j<D;j++){int o=C.direct(0,j,key);assert(o==F[j]);mx=max(mx,o);}double t2=now();
 cerr<<"parent "<<wanted<<" exact 4096 row scores direct "<<t2-t1<<"s FWHT "<<t1-t0<<"s speed "<<(t2-t1)/(t1-t0)<<" max "<<mx<<endl;
 int best=C.eval(A),cur=best;bestA=A;double st=now();uint64_t it=0,sweeps=0;int stale=0;array<int,6>order{0,1,2,3,4,5};
 auto announce=[&](){cerr<<"best "<<best<<" rows ";for(int r:bestA)cerr<<r<<' ';cerr<<"sweeps "<<sweeps<<" elapsed "<<now()-st<<endl;ofstream f("qcode24/experiments/best-parent-"+to_string(wanted)+"-seed-"+to_string(seed)+".txt");f<<wanted<<' '<<best<<endl;for(int r:bestA)f<<r<<' ';f<<endl;};announce();
 while(now()-st<budget){shuffle(order.begin(),order.end(),rng);int before=cur;for(int i:order){C.score(A,i,F);int mn=*min_element(F,F+D);int choices=0,r=A[i];for(int a=0;a<D;a++)if(F[a]==mn){if(rng()%(++choices)==0)r=a;}A[i]=r;cur=mn;it++;if(cur<best){best=cur;bestA=A;announce();if(!best){assert(C.eval(A)==0);cout<<"FOUND";for(int r:A)cout<<' '<<r;cout<<endl;return 0;}}}sweeps++;if(cur>=before)stale++;else stale=0;if(stale>=2){if(rng()%5==0){for(auto&x:A)x=rng()%D;cur=C.eval(A);}else{if(rng()%3==0)A=bestA;int k=1+rng()%3;for(int j=0;j<k;j++){int i=rng()%6;A[i]^=1u<<(rng()%12);}cur=C.eval(A);}stale=0;}if(sweeps%1000==0)cerr<<"progress "<<sweeps<<" best "<<best<<" row sweeps/s "<<sweeps/(now()-st)<<endl;}
 assert(C.eval(bestA)==best);cout<<"DONE parent "<<wanted<<" seed "<<seed<<" best "<<best<<" sweeps "<<sweeps<<" rows "<<it<<endl;
}
