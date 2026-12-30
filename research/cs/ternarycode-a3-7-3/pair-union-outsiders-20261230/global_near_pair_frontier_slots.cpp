// Exact simultaneous outsider test using matching + implication closure.
// For alpha99 union, select every unmatched vertex, exactly one endpoint
// per matched cross edge. Bool z_i = choose L_i. Cross conflict L_i--R_j
// is implication z_i => z_j. Unmatched L forces z_j=true, unmatched R
// forces z_i=false. An outside word w conflicting with R_i triggers true,
// conflicting with L_i triggers false. Propagate ambient bitsets of
// true-trigger outsiders along implication graph once; all candidates
// simultaneously tested. No per-outsider matching or SAT.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;using B=bitset<N>;B K[N],all;
int hd(int a,int b){int d=0;for(int j=0;j<7;j++,a/=3,b/=3)d+=a%3!=b%3;return d;}
vector<int> bits(B x){vector<int>r;for(size_t i=x._Find_first();i<N;i=x._Find_next(i))r.push_back(i);return r;}
struct Parent{B W;vector<B>omit;};
int main(int argc,char**argv){for(int i=0;i<N;i++){all.set(i);for(int j=0;j<i;j++)if(hd(i,j)<3)K[i].set(j),K[j].set(i);}int n;cin>>n;vector<Parent>P;
 for(int j=0;j<n;j++){vector<int>W(100);B A;for(int&x:W)cin>>x,A.set(x);assert(A.count()==100);vector<pair<int,int>>E;for(int i:W)for(int k:W)if(i<k&&K[i][k])E.emplace_back(i,k);if(E.size()>6)continue;
 vector<B>O;for(int z=0;z<(1<<E.size());z++){B q;for(int i=0;i<(int)E.size();i++)q.set(z>>i&1?E[i].first:E[i].second);if(find(O.begin(),O.end(),q)==O.end())O.push_back(q);}
 vector<B>M;for(auto q:O){bool nonmin=false;for(auto t:O)if(q!=t&&(t&~q).none())nonmin=true;if(!nonmin)M.push_back(q);}P.push_back({A,M});}
 struct Case{int a,b;B U,un,Q;vector<pair<int,int>>M;int cap;};vector<Case>best;long long pairs=0,cases=0,cap99=0;auto start=chrono::steady_clock::now();int sec=atoi(argv[1]);
 for(int a=0;a<(int)P.size();a++)for(int b=a;b<(int)P.size();b++){pairs++;
  for(auto o:P[a].omit)for(auto t:P[b].omit){cases++;B L=P[a].W&~(o|t),R=P[b].W&~(o|t),C=L&R;L&=~C;R&=~C;B U=L|R|C;auto V=bits(L),W=bits(R);
   int mate[N],rev[N];for(int v:W)mate[v]=-1;for(int u:V)rev[u]=-1;
   auto aug=[&](auto&&self,int u,B&seen)->bool{B Q=K[u]&R&~seen;for(size_t v=Q._Find_first();v<N;v=Q._Find_next(v)){if(seen[v])continue;seen.set(v);if(mate[v]<0||self(self,mate[v],seen)){mate[v]=u;rev[u]=v;return true;}}return false;};
   for(int u:V){B seen;aug(aug,u,seen);}
   vector<pair<int,int>>M;B unmatched=U,unL=L,unR=R;
   for(int v:W)if(mate[v]>=0){assert(unL[mate[v]]&&K[mate[v]][v]);M.emplace_back(mate[v],v);unmatched.reset(mate[v]);unmatched.reset(v);unL.reset(mate[v]);unR.reset(v);}
   int cap=U.count()-M.size();assert(cap<=99);if(cap<97)continue;cap99+=cap==99;
   B Q=all&~(P[a].W|P[b].W),zero=Q,one,two;
   auto step=[&](B z){two=(two&~z)|(one&z);one=(one&~z)|(zero&z);zero&=~z;};
   for(int x:bits(unmatched))step(K[x]);
   for(auto [x,y]:M)step(K[x]&K[y]);
   B E=zero;if(cap>=98)E|=one;if(cap==99)E|=two;
   if(E.count()<3)continue;
   best.push_back({a,b,U,unmatched,E,M,cap});

  }
 }
 sort(best.begin(),best.end(),[](const Case&a,const Case&b){if(a.Q.count()!=b.Q.count())return a.Q.count()>b.Q.count();return a.U.count()>b.U.count();});
 cout<<"pairs "<<pairs<<" cases "<<cases<<" cap99 "<<cap99<<" cases with eligible outsiders "<<best.size()<<endl;
 ofstream f(argv[2]);int limit=(argc>3?min(atoi(argv[3]),(int)best.size()):min(20,(int)best.size()));f<<limit<<"\n";
 for(int i=0;i<limit;i++){auto&q=best[i];f<<q.a<<" "<<q.b<<" "<<q.cap<<" "<<q.U.count()<<" "<<q.un.count()<<" "<<q.M.size()<<" "<<(argc>3?0:q.Q.count())<<"\n";for(int w:bits(q.U))f<<w<<" ";f<<"\n";for(int w:bits(q.un))f<<w<<" ";f<<"\n";for(auto [u,v]:q.M)f<<u<<" "<<v<<" ";f<<"\n";if(argc<=3)for(int w:bits(q.Q))f<<w<<" ";f<<"\n";cout<<i<<" parents "<<q.a<<" "<<q.b<<" cap "<<q.cap<<" union "<<q.U.count()<<" outsiders "<<q.Q.count()<<endl;}
}
