// Necessary edge-color relaxation of the exact hidden rook graph.
// Every occupied D1 edge changes one transformed digit; at each vertex
// at most two per color. Triangles monochromatic; squares alternating.
// A monochromatic simple path cycles through the three varying labels,
// hence length 0 mod3 endpoints require visible d>=3. A mono component
// cannot contain endpoints of an opposite-color edge. All lazy clauses
// reject a proven forbidden current color assignment, not an actual code.
#include<bits/stdc++.h>
#include "cadical.hpp"
using namespace std;using namespace CaDiCaL;
int F[243][5],W[2187][7],D[243][243];vector<int> NB[243];
void add(Solver&S,initializer_list<int>v){for(int x:v)S.add(x);S.add(0);}
struct R { int status,cuts,edges; };
long long oracle_calls=0,oracle_core_literals=0;int maxcore=0;
R solve(const vector<int>&V,int cap){
 bool occ[243]={};for(int x:V)occ[x]=true;
 vector<pair<int,int>> E;int id[243][243]={};vector<pair<int,int>> A[243];
 for(int x:V)for(int y:NB[x])if(occ[y]&&x<y){E.push_back({x,y});int k=E.size();id[x][y]=id[y][x]=k;A[x].push_back({y,k});A[y].push_back({x,k});}
 Solver S;S.set("quiet",1);if(E.empty())return {0,0,0};
 auto equal=[&](int a,int b){add(S,{-a,b});add(S,{a,-b});};
 auto neq=[&](int a,int b){add(S,{a,b});add(S,{-a,-b});};
 auto nae=[&](int a,int b,int c){add(S,{a,b,c});add(S,{-a,-b,-c});};
 add(S,{1}); // swap the two transformed coordinates WLOG.
 for(int x:V){
  auto&a=A[x];int n=a.size();
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   int y=a[i].first,z=a[j].first,e=a[i].second,f=a[j].second;
   if(id[y][z]){equal(e,f);equal(e,id[y][z]);}
   for(auto[w,g]:A[y])if(w!=x&&w!=z&&id[w][z]){neq(e,f);equal(e,id[w][z]);equal(f,g);}
   for(int k=j+1;k<n;k++)nae(e,f,a[k].second);
  }
 }
 for(auto[y,z]:E)for(auto[x,e]:A[y])if(x!=z)for(auto[w,f]:A[z])if(w!=x&&w!=y&&D[x][w]<=2)nae(e,id[y][z],f);
 // Slave in transformed coordinates. Its edge variables match master E IDs.
 Solver T;T.set("quiet",1);int M=E.size();int ix[243];fill(ix,ix+243,-1);for(int i=0;i<(int)V.size();i++)ix[V[i]]=i;
 auto l=[&](int x,int k,int a){return M+1+6*ix[x]+3*k+a;};
 for(int x:V)for(int k=0;k<2;k++){
   add(T,{l(x,k,0),l(x,k,1),l(x,k,2)});
   for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)add(T,{-l(x,k,a),-l(x,k,b)});
 }
 // Color=true: s changes and t equal; false vice versa.
 for(int k=1;k<=M;k++){auto[x,y]=E[k-1];for(int a=0;a<3;a++){
   add(T,{-k,-l(x,0,a),-l(y,0,a)});add(T,{-k,-l(x,1,a),l(y,1,a)});add(T,{-k,-l(y,1,a),l(x,1,a)});
   add(T,{k,-l(x,1,a),-l(y,1,a)});add(T,{k,-l(x,0,a),l(y,0,a)});add(T,{k,-l(y,0,a),l(x,0,a)});
 }}
 for(int x:V)for(int y:V)if(x<y&&D[x][y]==2)for(int a=0;a<3;a++)for(int b=0;b<3;b++)add(T,{-l(x,0,a),-l(y,0,a),-l(x,1,b),-l(y,1,b)});
 int cuts=0;
 for(int it=0;it<cap;it++){
  S.limit("conflicts",2000);int r=S.solve();if(r!=10)return {r,cuts,(int)E.size()};
  vector<int>color(E.size()+1);for(int i=1;i<=(int)E.size();i++)color[i]=S.val(i)>0;
  vector<int>bad;
  for(int c=0;c<2&&bad.empty();c++){
   bool seen[243]={};
   for(int root:V){
    if(seen[root])continue;vector<int>Q;vector<int>edges;int prev[243];fill(prev,prev+243,0);
    queue<int>q;q.push(root);seen[root]=true;
    while(!q.empty()){int x=q.front();q.pop();Q.push_back(x);for(auto[y,k]:A[x])if(color[k]==c){if(x<y)edges.push_back(k);if(!seen[y])seen[y]=true,q.push(y);}}
    if(edges.empty())continue;
    // Edges in a component have one color. Any different-color edge
    // joining its vertices is impossible (same conserved digit).
    for(int i=0;i<(int)Q.size()&&bad.empty();i++)for(int j=i+1;j<(int)Q.size();j++){
     int k=id[Q[i]][Q[j]];if(k&&color[k]!=c){bad=edges;bad.push_back(k);break;}
    }
    if(!bad.empty())break;
    // degree <=2; choose endpoint if path, else arbitrary cycle root.
    int first=Q[0];for(int x:Q){int deg=0;for(auto[y,k]:A[x])deg+=color[k]==c;if(deg==1){first=x;break;}}
    if(edges.size()==Q.size()&&edges.size()%3){bad=edges;break;}
    vector<int>L;int p=-1,x=first;
    do{L.push_back(x);int next=-1;for(auto[y,k]:A[x])if(color[k]==c&&y!=p){next=y;break;}p=x;x=next;}while(x>=0&&x!=first);
    assert(L.size()==Q.size());
    for(int i=0;i<(int)L.size()&&bad.empty();i++)for(int j=i+3;j<(int)L.size();j+=3)if(D[L[i]][L[j]]<=2){
      for(int k=i+1;k<=j;k++)bad.push_back(id[L[k-1]][L[k]]);
      break;
    }
    if(!bad.empty())break;
   }
  }
  if(bad.empty()){
    oracle_calls++;for(int k=1;k<=M;k++)T.assume(color[k]?k:-k);
    T.limit("conflicts",3000);int tr=T.solve();
    if(tr==10){
      ofstream o("/tmp/a373-edge-color-oracle-ANSWER.txt");for(int x:V){int st[2]={-1,-1};for(int k=0;k<2;k++)for(int a=0;a<3;a++)if(T.val(l(x,k,a))>0)st[k]=a;assert(st[0]>=0&&st[1]>=0);for(int a:F[x])o<<a;o<<(2*(st[0]+st[1])%3)<<((2*(st[0]-st[1]+3))%3)<<"\n";}return {10,cuts,(int)E.size()};
    }
    if(tr==0)return {0,cuts,(int)E.size()};
    for(int k=1;k<=M;k++)if(T.failed(color[k]?k:-k))bad.push_back(k);
    if(bad.empty())return {20,cuts,(int)E.size()};
    oracle_core_literals+=bad.size();maxcore=max(maxcore,(int)bad.size());
  }
  sort(bad.begin(),bad.end());bad.erase(unique(bad.begin(),bad.end()),bad.end());for(int k:bad)S.add(color[k]?-k:k);S.add(0);cuts++;
 }
 return {0,cuts,(int)E.size()};
}
int main(int argc,char**argv){
 for(int x=0;x<243;x++){int q=x;for(int k=4;k>=0;k--)F[x][k]=q%3,q/=3;}
 for(int x=0;x<2187;x++){int q=x;for(int k=6;k>=0;k--)W[x][k]=q%3,q/=3;}
 for(int x=0;x<243;x++)for(int y=0;y<243;y++){for(int k=0;k<5;k++)D[x][y]+=F[x][k]!=F[y][k];if(D[x][y]==1)NB[x].push_back(y);}
 int n,m,c;cin>>n>>m>>c;vector<array<int,99>>P(n);vector<array<int,5>>T(m);for(auto&a:P)for(int&w:a)cin>>w;for(auto&a:T)for(int&t:a)cin>>t;vector<array<int,3>>K(c);for(auto&a:K)for(int&v:a)cin>>v;
 shuffle(K.begin(),K.end(),mt19937(17));int N=min(c,atoi(argv[1])),sat=0,unsat=0,unk=0,mc=0;long long cuts=0;
 ofstream hit("/tmp/a373-edge-color-relaxation-hits.txt"),unknown("/tmp/a373-edge-color-relaxation-unknown.txt");
 for(int z=0;z<N;z++){auto[p,t,x]=K[z];vector<int>V;for(int w:P[p]){int v=0;for(int j:T[t])v=3*v+W[w][j];V.push_back(v);}V.push_back(x);R r=solve(V,atoi(argv[2]));cuts+=r.cuts;mc=max(mc,r.cuts);if(r.status==10){sat++;cout<<"ACTUAL SAT ANSWER "<<p<<" "<<t<<" "<<x<<endl;break;}else if(r.status==20){unsat++;hit<<p<<" "<<t<<" "<<x<<"\n";}else{unk++;unknown<<p<<" "<<t<<" "<<x<<"\n";}if((z+1)%1000==0)cout<<"tests "<<z+1<<" sat "<<sat<<" exploratory unsat "<<unsat<<" unknown "<<unk<<" cuts "<<cuts<<" max "<<mc<<" oracle calls "<<oracle_calls<<" core literals "<<oracle_core_literals<<" max core "<<maxcore<<endl;}
 cout<<"END "<<N<<" sat "<<sat<<" exploratory unsat "<<unsat<<" unknown "<<unk<<" cuts "<<cuts<<" max "<<mc<<" oracle calls "<<oracle_calls<<" core literals "<<oracle_core_literals<<" max core "<<maxcore<<endl;
}
