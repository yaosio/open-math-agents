// Exact three-outside constructive search from certified matching slots.
// Choose precisely cap-97 slots to omit (cap 97,98,99). Propagate all
// outsiders' true-trigger bitsets in remaining monotone implication
// graph. Individual contradictions removed. Pair compatibility iff no
// cross true/false trigger conflict, so triple feasibility is a clique
// of size3 in the resulting compatibility graph (no higher-order
// constraint: closure preserves union of unit true assignments).
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;using B=bitset<N>;B K[N],all;
int hd(int a,int b){int d=0;for(int j=0;j<7;j++,a/=3,b/=3)d+=a%3!=b%3;return d;}
vector<int> bits(B x){vector<int>r;for(size_t i=x._Find_first();i<N;i=x._Find_next(i))r.push_back(i);return r;}
int main(int argc,char**argv){for(int i=0;i<N;i++){all.set(i);for(int j=0;j<i;j++)if(hd(i,j)<3)K[i].set(j),K[j].set(i);}
 int n;cin>>n;int limit=argc>1?atoi(argv[1]):n;long long slots=0,pre=0,ind=0,edges=0;auto start=chrono::steady_clock::now();
 for(int h=0;h<n&&h<limit;h++){
  int a,b,cap,nu,ns,m,nq;cin>>a>>b>>cap>>nu>>ns>>m>>nq;B U,un,Q0,used,left,right;vector<int>single(ns);vector<pair<int,int>>M(m);int w;for(int i=0;i<nu;i++)cin>>w,U.set(w);for(int&i:single)cin>>i,un.set(i);
  for(auto&[x,y]:M){cin>>x>>y;assert(U[x]&&U[y]&&K[x][y]&&!used[x]&&!used[y]&&!un[x]&&!un[y]);used.set(x);used.set(y);left.set(x);right.set(y);}
  assert((used|un)==U&&ns+m==cap&&cap>=97&&cap<=99);for(int x:bits(left))assert((K[x]&left).none());for(int y:bits(right))assert((K[y]&right).none());for(int x:bits(un))assert((K[x]&un).none());
  for(int i=0;i<nq;i++)cin>>w,Q0.set(w);assert((U&Q0).none());
  vector<B>loss;for(int x:single)loss.push_back(K[x]);for(auto [x,y]:M)loss.push_back(K[x]&K[y]);assert(loss.size()==size_t(cap));
  B zero=Q0,one,two;for(auto z:loss){two=(two&~z)|(one&z);one=(one&~z)|(zero&z);zero&=~z;}
  vector<vector<int>>g(m);for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(i!=j&&K[M[i].first][M[j].second])g[i].push_back(j);
  vector<pair<int,int>>O;if(cap==99){for(int i=0;i<cap;i++)for(int j=i+1;j<cap;j++)O.emplace_back(i,j);}else if(cap==98){for(int i=0;i<cap;i++)O.emplace_back(i,-1);}else O.emplace_back(-1,-1);
  long long locpre=0,locind=0,locedges=0,locslots=0;
  for(auto [s,t]:O){B Q=zero;if(s>=0)Q|=one&loss[s];if(t>=0)Q|=(one&loss[t])|(two&loss[s]&loss[t]);if(Q.count()<3)continue;slots++;locslots++;pre+=Q.count();locpre+=Q.count();
   B un0=un;int omit1=-1,omit2=-1;if(s>=0){if(s<ns)un0.reset(single[s]);else omit1=s-ns;}if(t>=0){if(t<ns)un0.reset(single[t]);else omit2=t-ns;}
   vector<B>T(m),F(m);vector<char>inq(m);queue<int>q;
   for(int i=0;i<m;i++)if(i!=omit1&&i!=omit2){auto [x,y]=M[i];T[i]=K[y]&Q;F[i]=K[x]&Q;if((K[y]&un0).any())T[i]=Q;if((K[x]&un0).any())F[i]=Q;if(T[i].any())q.push(i),inq[i]=1;}
   while(!q.empty()){int i=q.front();q.pop();inq[i]=0;for(int j:g[i])if(j!=omit1&&j!=omit2){B z=T[i]&~T[j];if(z.any()){T[j]|=z;if(!inq[j])q.push(j),inq[j]=1;}}}
   B bad;for(int i=0;i<m;i++)if(i!=omit1&&i!=omit2)bad|=T[i]&F[i];Q&=~bad;ind+=Q.count();locind+=Q.count();if(Q.count()<3)continue;
   vector<int>V=bits(Q);vector<B>A(V.size());
   for(int i=0;i<(int)V.size();i++){int x=V[i];B Y=Q&~K[x];Y.reset(x);
    for(int j=0;j<m&&Y.any();j++)if(j!=omit1&&j!=omit2){if(T[j][x])Y&=~F[j];if(F[j][x])Y&=~T[j];}A[i]=Y;edges+=Y.count();locedges+=Y.count();}
   for(int i=0;i<(int)V.size();i++)for(int j=i+1;j<(int)V.size();j++)if(A[i][V[j]]){B Z=A[i]&A[j];if(Z.none())continue;int x=V[i],y=V[j],z=Z._Find_first();B S=un0;
    for(int k=0;k<m;k++)if(k!=omit1&&k!=omit2)S.set(T[k][x]||T[k][y]||T[k][z]?M[k].first:M[k].second);
    assert(S.count()==97);S.set(x);S.set(y);S.set(z);assert(S.count()==100);for(int w:bits(S))assert((K[w]&S).none());cout<<"ACTUAL100 VERIFIED case "<<h<<" parents "<<a<<" "<<b<<" outsiders "<<x<<" "<<y<<" "<<z<<endl;ofstream f("/tmp/a373-near-pair-plus-three-ANSWER.txt");for(int w:bits(S))f<<w<<" ";f<<"\n";return 0;}
  }
  cout<<"case "<<h<<" parents "<<a<<" "<<b<<" cap "<<cap<<" slots "<<locslots<<" pre "<<locpre<<" after "<<locind<<" directed edges "<<locedges<<" no triple"<<endl;
 }
 cout<<"END slots "<<slots<<" pre "<<pre<<" after "<<ind<<" directed edges "<<edges<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
