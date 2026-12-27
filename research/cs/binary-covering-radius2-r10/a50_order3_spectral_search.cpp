#include <bits/stdc++.h>
using namespace std;
struct Pair{array<short,3> id; int n=0;};
int main(int argc,char**argv){
 int f=atoi(argv[1]),a=atoi(argv[2]),iters=atoi(argv[3]),seeds=atoi(argv[4]),seed=argc>5?atoi(argv[5]):1,b=(50-a)/3;
 mt19937 rng(seed);int r=(10-f)/2,F=1<<f;
 auto rot=[&](int x){int y=x&(F-1);for(int i=0;i<r;i++){int k=(x>>(f+2*i))&3,k2=(k==0?0:k==1?2:k==2?3:1);y|=k2<<(f+2*i);}return y;};
 vector<vector<int>> orb;array<int,1024> oid;oid.fill(-1);
 for(int x=0;x<1024;x++)if(oid[x]<0){vector<int> v;int y=x;do{v.push_back(y);oid[y]=orb.size();y=rot(y);}while(y!=x);orb.push_back(v);}
 int N=orb.size();vector<Pair> tab(N*N);
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){
  vector<int> v;for(int x:orb[i])for(int y:orb[j])if(x!=y)v.push_back(oid[x^y]);
  sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());assert(v.size()<=3);
  auto &p=tab[i*N+j];p.n=v.size();for(int k=0;k<p.n;k++)p.id[k]=v[k];
 }
 vector<int> fix,tri;for(int i=0;i<N;i++)(orb[i].size()==1?fix:tri).push_back(i);
 vector<int> counts(N),sel;vector<char> used(N);
 auto adjust=[&](int i,int j,int d,int &cost){auto &p=tab[i*N+j];for(int k=0;k<p.n;k++){int q=p.id[k],old=counts[q];counts[q]+=d;if(old==0&&counts[q])cost-=orb[q].size();if(old&&counts[q]==0)cost+=orb[q].size();assert(counts[q]>=0);}};
 auto add=[&](int x,int &cost){for(int y:sel)if(y>=0)adjust(x,y,1,cost);adjust(x,x,1,cost);used[x]=1;};
 auto rem=[&](int x,int &cost){for(int y:sel)if(y>=0)adjust(x,y,-1,cost);adjust(x,x,-1,cost);used[x]=0;};
 vector<vector<int>> wf(N,vector<int>(N));
 for(int o=0;o<N;o++)for(int u=1;u<N;u++)for(int x:orb[o])wf[o][u]+=((__builtin_popcount(x&orb[u][0])&1)?-1:1);
 double lambda=argc>6?atof(argv[6]):0.5;
 auto penalty=[&](const vector<int>& w){int p=0;for(int u=1;u<N;u++)p+=max(0,abs(w[u])-16)*orb[u].size();return p;};
 vector<int> w(N),w2(N);int global=1024,localfeas=1024;
 for(int run=0;run<seeds;run++){
  fill(counts.begin(),counts.end(),0);fill(used.begin(),used.end(),0);sel.clear();int cost=1023;
  shuffle(fix.begin(),fix.end(),rng);shuffle(tri.begin(),tri.end(),rng);
  for(int i=0;i<a;i++){add(fix[i],cost);sel.push_back(fix[i]);}
  for(int i=0;i<b;i++){add(tri[i],cost);sel.push_back(tri[i]);}
  fill(w.begin(),w.end(),0);for(int o:sel)for(int u=1;u<N;u++)w[u]+=wf[o][u];
 int pen=penalty(w),local=cost;vector<int> best=sel;double t0=5.0,t1=0.20;
  for(int it=0;it<iters;it++){
   int pos=rng()%sel.size(),x=sel[pos],y=-1;auto &pool=orb[x].size()==1?fix:tri;
   if(rng()%4!=0){
    // Choose a missing difference and a partner of the right orbit type.
    for(int k=0;k<12&&y<0;k++){
     int q=1+rng()%(N-1);if(counts[q])continue;
     for(int m=0;m<8;m++){
      int p=rng()%sel.size();if(p==pos)continue;
      int c=oid[orb[q][0]^orb[sel[p]][rng()%orb[sel[p]].size()]];
      if(!used[c]&&orb[c].size()==orb[x].size()){y=c;break;}
     }
    }
   }
   if(y<0){for(int k=0;k<20;k++){int c=pool[rng()%pool.size()];if(!used[c]){y=c;break;}}}
   if(y<0)continue;
   int old=cost;sel[pos]=-1;rem(x,cost);add(y,cost);sel[pos]=y;
   double frac=(it%(max(1,iters/4)))/double(max(1,iters/4)),temp=t0*pow(t1/t0,frac);
   for(int u=1;u<N;u++)w2[u]=w[u]-wf[x][u]+wf[y][u];
   int pp=penalty(w2);double delta=cost-old+lambda*(pp-pen);
   if(delta>0&&generate_canonical<double,32>(rng)>=exp(-delta/temp)){sel[pos]=-1;rem(y,cost);add(x,cost);sel[pos]=x;assert(cost==old);}else{w.swap(w2);pen=pp;}
   if(cost<local){local=cost;best=sel;}
   if(pen==0&&cost<localfeas){localfeas=cost;cout<<"FEAS "<<cost<<" seed "<<run<<" iter "<<it<<" points";for(int o:sel)for(int z:orb[o])cout<<" "<<z;cout<<endl;}
   if(cost<global){global=cost;cout<<"BEST "<<f<<" "<<a<<" "<<b<<" "<<global<<" seed "<<run<<" iter "<<it<<" points";for(int o:sel)for(int z:orb[o])cout<<" "<<z;cout<<endl;if(!global)return 0;}
  }
  cout<<"run "<<run<<" local "<<local<<" global "<<global<<endl;
 }
}
