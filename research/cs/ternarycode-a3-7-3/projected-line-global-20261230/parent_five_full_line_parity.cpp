// Occupancy-only necessary condition: full line intersection graph bipartite.
// Hidden label change of a D1 edge changes exactly one of s=a+b,t=a-b.
// Full lines are monochrome; intersecting full lines must opposite as
// they provide four distinct incident labels with visible pair distance<=2.
#include <bits/stdc++.h>
using namespace std;
int F[243][5], W[2187][7], L[243][5], lines[405][3];
int main(){
 for(int x=0;x<243;x++){int q=x;for(int k=4;k>=0;k--)F[x][k]=q%3,q/=3;}
 for(int x=0;x<2187;x++){int q=x;for(int k=6;k>=0;k--)W[x][k]=q%3,q/=3;}
 int nline=0;for(int j=0;j<5;j++)for(int x=0;x<243;x++)if(!F[x][j]){
   int s=1;for(int k=j+1;k<5;k++)s*=3;
   for(int a=0;a<3;a++)L[x+a*s][j]=nline,lines[nline][a]=x+a*s;nline++;
 }
 int n,m,c;cin>>n>>m>>c;vector<array<int,99>> P(n);vector<array<int,5>> T(m);for(auto&a:P)for(int&w:a)cin>>w;for(auto&a:T)for(int&t:a)cin>>t;
 int op=-1,ot=-1;bool occ[243]={};int hit=0,maxlines=0;ofstream out("/tmp/a373-full-line-parity-hits.txt"),surv("/tmp/a373-full-line-parity-survivors.txt"),cert("/tmp/a373-full-line-parity-cycles.txt");
 for(int z=0;z<c;z++){int p,t,x;cin>>p>>t>>x;if(p!=op||t!=ot){fill(occ,occ+243,false);for(int w:P[p]){int v=0;for(int j:T[t])v=3*v+W[w][j];occ[v]=true;}op=p;ot=t;}
  occ[x]=true;bool full[405];int color[405],parent[405];fill(color,color+405,-1);fill(parent,parent+405,-1);int nf=0;for(int i=0;i<405;i++)nf+=(full[i]=occ[lines[i][0]]&&occ[lines[i][1]]&&occ[lines[i][2]]);maxlines=max(maxlines,nf);int u0=-1,v0=-1;
  for(int j=0;j<405&&u0<0;j++)if(full[j]&&color[j]<0){
    queue<int>q;q.push(j);color[j]=0;
    while(!q.empty()&&u0<0){int u=q.front();q.pop();for(int w:lines[u])for(int k=0;k<5;k++){int v=L[w][k];if(v==u||!full[v])continue;if(color[v]<0)color[v]=color[u]^1,parent[v]=u,q.push(v);else if(color[v]==color[u]){u0=u;v0=v;break;}}}
  }
  if(u0>=0){hit++;out<<p<<" "<<t<<" "<<x<<"\n";vector<int>a,b;for(int k=u0;k>=0;k=parent[k])a.push_back(k);for(int k=v0;k>=0;k=parent[k])b.push_back(k);while(a.size()>1&&b.size()>1&&a[a.size()-2]==b[b.size()-2])a.pop_back(),b.pop_back();if(a.back()==b.back())b.pop_back();reverse(b.begin(),b.end());a.insert(a.end(),b.begin(),b.end());cert<<p<<" "<<t<<" "<<x<<" :";for(int k:a)cert<<" ["<<lines[k][0]<<","<<lines[k][1]<<","<<lines[k][2]<<"]";cert<<"\n";}
  else surv<<p<<" "<<t<<" "<<x<<"\n";occ[x]=false;
 }
 cout<<"END "<<c<<" hits "<<hit<<" maxlines "<<maxlines<<"\n";
}
