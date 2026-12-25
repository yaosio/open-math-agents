// Sound fixed-point on candidate topological order + terminal pairs.
// Left-commutation to a refuted order forces a maximum-parent threshold.
// Restrict the union of possible conditional dependency arcs accordingly,
// then re-run upper-bound tests. Iterate; no circular assumption.
#include<bits/stdc++.h>
using namespace std;using A=array<int,14>;
struct E{int v,rev,cap,cost;};
int flowbound(A const&cap,A const&parents,int term){
 constexpr int S=28,T=29,N=30;vector<E>g[N];
 auto add=[&](int u,int v,int c,int w){g[u].push_back({v,(int)g[v].size(),c,w});g[v].push_back({u,(int)g[u].size()-1,0,-w});};
 for(int i=1;i<14;i++)if(cap[i]){
  add(S,2*i,7,0);add(2*i,2*i+1,cap[i],-1);
  if(term>>i&1)add(2*i+1,T,1,0);
  for(int j=i+1;j<14;j++)if(cap[j]&&(parents[j]>>i&1))add(2*i+1,2*j,7,0);
 }
 int cost=0;
 for(int f=0;f<7;f++){
  int d[N],pa[N],pe[N];bool in[N]{};fill(d,d+N,1000000);d[S]=0;queue<int>q;q.push(S);in[S]=true;
  while(!q.empty()){int u=q.front();q.pop();in[u]=false;for(int j=0;j<(int)g[u].size();j++){auto&e=g[u][j];if(e.cap&&d[e.v]>d[u]+e.cost){d[e.v]=d[u]+e.cost;pa[e.v]=u;pe[e.v]=j;if(!in[e.v]){q.push(e.v);in[e.v]=true;}}}}
  if(d[T]==1000000)return 0;cost-=d[T];for(int u=T;u!=S;u=pa[u]){auto&e=g[pa[u]][pe[u]];e.cap--;g[u][e.rev].cap++;}
 }
 return cost;
}
int bound(A const&mate,int term,A const&threshold,int &why){
 A par{},reach{},cap{},var{},lam{};int m=0;for(int i=0;i<14;i++)if(i<mate[i])var[i]=var[mate[i]]=m++;
 // Among canonical nonunconditional rows, p can be chosen iff either
 // it itself meets the threshold, or another compatible non-own guard does.
 for(int j=1;j<14;j++){int eligible=((1<<j)-1)&~(1<<mate[j]);int need=eligible&~((1<<max(0,threshold[j]))-1);
  for(int p=0;p<j;p++)if(p!=mate[j]){
   if(p>=threshold[j]||(need&~(1<<mate[p])))par[j]|=1<<p;
  }
  // No conditional or unconditional action can activate this literal.
  bool unconditional=mate[j]<j&&mate[j]>=threshold[j];
  if((term>>j&1)&&!par[j]&&!unconditional){why=0;return 0;}
 }
 for(int i=13;i>=0;i--){reach[i]=1<<i;for(int j=i+1;j<14;j++)if(par[j]>>i&1)reach[i]|=reach[j];cap[i]=__builtin_popcount((unsigned)(reach[i]&term));}
 cap[0]=0;
 for(int i=0;i<14;i++)if(i<mate[i]){int j=mate[i],a=cap[i],b=cap[j];cap[i]=min(a,b+(term>>i&1));cap[j]=min(b,a+(term>>j&1));}
 int total=0;
 for(int i=0;i<14;i++)if(i<mate[i]){int j=mate[i],s=cap[i]+cap[j];if(!(reach[i]>>j&1))s=min(s,__builtin_popcount((unsigned)((reach[i]|reach[j])&term)));total+=s;}
 if(total<51){why=1;return total;}
 // Weighted increasing chain DP, exact certificate at any lambda.
 auto dual=[&](){int d[14]{},out=0;for(int j=1;j<14;j++)if(cap[j]){int b=0,p=par[j];while(p){int i=__builtin_ctz((unsigned)p);p&=p-1;if(i)b=max(b,d[i]);}d[j]=b+4+((term>>j&1)?-lam[var[j]]:lam[var[j]]);if(term>>j&1)out+=d[j];}for(int j=0;j<7;j++)out+=(j==var[0]?lam[j]:max(0,lam[j]));return out;};
 int best=dual();for(int s=0;s<4;s++){int prev=best;for(int j=0;j<7;j++){int c=lam[j];for(int q=-12;q<=12;q++){lam[j]=q;int u=dual();if(u<best){best=u;c=q;}}lam[j]=c;if(best<204){why=2;return best/4;}}if(best==prev)break;}
 total=min(total,best/4);if(total<51){why=2;return total;}
 int f=flowbound(cap,par,term);if(f<51){why=3;return f;}why=4;return min(total,f);
}
using Dict=map<A,set<int>>;
int main(int argc,char**argv){ifstream f(argv[1]);Dict D;A a;int k,z;while(f>>a[0]){for(int j=1;j<14;j++)f>>a[j];f>>k;while(k--){f>>z;D[a].insert(z);}}
 auto t=chrono::steady_clock::now();int round=0;
 while(true){Dict next;long long counts[5]{},all=0,forced=0;for(auto&[a,T]:D)for(int z:T){
  A threshold;for(int j=0;j<14;j++)threshold[j]=(z>>j&1)?0:-1;
  for(int j=1;j<14;j++)for(int k=j-1;k>=0;k--){
    A p;for(int a=0;a<14;a++)p[a]=a;p[j]=k;for(int a=k;a<j;a++)p[a]=a+1;
    A q;int zz=0;for(int i=0;i<14;i++){q[p[i]]=p[a[i]];zz|=(z>>i&1)<<p[i];}
    auto it=D.find(q);if(it==D.end()||!it->second.count(zz)){threshold[j]=max(threshold[j],k);forced+=k==j-1;break;}
  }
  int why;int b=bound(a,z,threshold,why);assert((b>=51)==(why==4));counts[why]++;all++;if(b>=51)next[a].insert(z);
 }
 cout<<"ROUND "<<++round<<" orders "<<D.size()<<" assignments "<<all<<" cuts invalid "<<counts[0]<<" cap "<<counts[1]<<" dual "<<counts[2]<<" flow "<<counts[3]<<" remaining "<<counts[4]<<" orders "<<next.size()<<" forced immediate "<<forced<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 D.swap(next);if(counts[4]==all||!counts[4])break;
 }
 ofstream out(argv[2]);for(auto&[a,T]:D){for(int x:a)out<<x<<" ";out<<T.size();for(int z:T)out<<" "<<z;out<<"\n";}
}
