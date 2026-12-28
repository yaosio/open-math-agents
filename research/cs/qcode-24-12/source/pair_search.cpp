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
 void pairscore(const array<int,6>&A,int i,int j,int F[5][D],int& total){int key[E],head[256],next[E];fill(head,head+256,-1);for(int e=0;e<E;e++){int k=0,b=0;for(int u=0;u<6;u++)if(u!=i&&u!=j){k|=row(u,A[u],e)<<(2*b);b++;}key[e]=k;}for(int d=0;d<5;d++)fill(F[d],F[d]+D,0);total=0;for(int e=0;e<E;e++){int k=key[e];for(int q=head[k];q>=0;q=next[q]){int v=t[e]^t[q],c1=((h[e]^h[q])>>(2*i))&3,c2=((h[e]^h[q])>>(2*j))&3;total++;for(int d=0;d<5;d++){int c=d==4?c2:c1^mul[d][c2];for(int a=1;a<4;a++)F[d][fp[a][v]]+=tr[mul[a][c]]?-1:1;}}next[e]=head[k];head[k]=e;}for(int d=0;d<5;d++)for(int step=1;step<D;step*=2)for(int b=0;b<D;b+=2*step)for(int q=0;q<step;q++){int x=F[d][b+q],y=F[d][b+q+step];F[d][b+q]=x+y;F[d][b+q+step]=x-y;}}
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
 int seedid=seed;if(argc>4){ifstream f(argv[4]);int p,sc;f>>p>>sc;assert(p==wanted);for(auto&x:A)f>>x;}
 int F[5][D],mult[4][D];for(int d=0;d<4;d++)for(int x=0;x<D;x++){int t=0;for(int k=0;k<6;k++)t|=mul[d][(x>>(2*k))&3]<<(2*k);mult[d][x]=t;}
 int best=C.eval(A),cur=best;bestA=A;double st=now();uint64_t it=0,sweeps=0;int stale=0;vector<pair<int,int>> order;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)order.push_back({i,j});
 auto announce=[&](){cerr<<"best "<<best<<" rows ";for(int r:bestA)cerr<<r<<' ';cerr<<"sweeps "<<sweeps<<" elapsed "<<now()-st<<endl;ofstream f("qcode24/experiments/pair-best-parent-"+to_string(wanted)+"-seed-"+to_string(seed)+".txt");f<<wanted<<' '<<best<<endl;for(int r:bestA)f<<r<<' ';f<<endl;};announce();
 bool tested=false;while(now()-st<budget){shuffle(order.begin(),order.end(),rng);int before=cur;for(auto [i,j]:order){int total;double t0=now();C.pairscore(A,i,j,F,total);double t1=now();int mn=INT_MAX,rr=0,ss=0;for(int s=0;s<D;s++){int b=total+F[4][s];int s2=mult[2][s],s3=mult[3][s];for(int r=0;r<D;r++){int v=b+F[0][r]+F[1][r^s]+F[2][r^s2]+F[3][r^s3];if(v<mn){mn=v;rr=r;ss=s;}}}double t2=now();assert(mn>=0&&mn%16==0);mn/=16;
 if(!tested){for(int z=0;z<20;z++){auto X=A;int r=rng()%D,s=rng()%D;X[i]=r;X[j]=s;int v=total+F[4][s]+F[0][r]+F[1][r^s]+F[2][r^mult[2][s]]+F[3][r^mult[3][s]];assert(v%16==0&&C.eval(X)==v/16);}cerr<<"exact 16777216 pair scores prep="<<t1-t0<<" scan="<<t2-t1<<" sec, direct sample passed"<<endl;tested=true;}
 A[i]=rr;A[j]=ss;cur=mn;assert(C.eval(A)==cur);it++;if(cur<best){best=cur;bestA=A;announce();if(!best){cout<<"FOUND";for(int r:A)cout<<' '<<r;cout<<endl;return 0;}}if(now()-st>=budget)break;}sweeps++;if(cur>=before)stale++;else stale=0;if(stale>=1){if(rng()%4==0)A=bestA;int k=1+rng()%3;for(int z=0;z<k;z++){int i=rng()%6;A[i]^=1u<<(rng()%12);}cur=C.eval(A);stale=0;}if(sweeps%10==0)cerr<<"progress "<<sweeps<<" best "<<best<<endl;}
 cout<<"DONE parent "<<wanted<<" seed "<<seed<<" best "<<best<<" pairmoves "<<it<<endl;
}
