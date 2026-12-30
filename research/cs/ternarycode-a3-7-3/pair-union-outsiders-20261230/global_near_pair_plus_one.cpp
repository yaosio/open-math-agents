// Exact constructive recombination plus ONE arbitrary ambient outsider.
// Two-parent endpoint-cover cases leave a bipartite conflict graph.
// If maximum matching gives alpha=99, every 99-subset chooses all
// unmatched vertices and exactly one endpoint of each matched edge.
// Thus an outsider compatible with a 99-subset must avoid conflict with
// unmatched vertices and with BOTH endpoints of any matched edge.
// Cheap ambient bitset pruning; survivor checked by fresh exact maximum
// matching, and actual 100-word witness reconstructed/verified.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;using B=bitset<N>;B K[N],all;
int hd(int a,int b){int c=0;for(int j=0;j<7;j++,a/=3,b/=3)c+=a%3!=b%3;return c;}
vector<int> bits(B x){vector<int>r;for(size_t i=x._Find_first();i<N;i=x._Find_next(i))r.push_back(i);return r;}
struct Parent{B W;vector<B>omit;};struct Match{vector<pair<int,int>>e;B independent;};
Match match(B L,B R){int mate[N],rev[N];auto U=bits(L),V=bits(R);for(int u:U)rev[u]=-1;for(int v:V)mate[v]=-1;
 auto aug=[&](auto&&self,int u,B&seen)->bool{B Q=K[u]&R&~seen;for(auto v:bits(Q)){if(seen[v])continue;seen.set(v);if(mate[v]<0||self(self,mate[v],seen)){mate[v]=u;rev[u]=v;return true;}}return false;};
 for(int u:U){B seen;aug(aug,u,seen);}
 Match m;B used;for(int v:V)if(mate[v]>=0){assert(L[mate[v]]&&K[mate[v]][v]&&!used[mate[v]]);used.set(mate[v]);m.e.emplace_back(mate[v],v);}
 B l,r;queue<int>q;for(int u:U)if(rev[u]<0)l.set(u),q.push(u);
 while(!q.empty()){int u=q.front();q.pop();B Z=K[u]&R&~r;if(rev[u]>=0)Z.reset(rev[u]);for(int v:bits(Z)){r.set(v);assert(mate[v]>=0);if(!l[mate[v]])l.set(mate[v]),q.push(mate[v]);}}
 m.independent=l|(R&~r);assert(m.independent.count()==L.count()+R.count()-m.e.size());return m;
}
int main(int argc,char**argv){for(int i=0;i<N;i++){all.set(i);for(int j=0;j<i;j++)if(hd(i,j)<3)K[i].set(j),K[j].set(i);}int n;cin>>n;vector<Parent>P;
 for(int j=0;j<n;j++){vector<int>W(100);B A;for(int&x:W)cin>>x,A.set(x);assert(A.count()==100);vector<pair<int,int>>E;for(int i:W)for(int k:W)if(i<k&&K[i][k])E.emplace_back(i,k);if(E.size()>6)continue;
 vector<B>O;for(int z=0;z<(1<<E.size());z++){B q;for(int i=0;i<(int)E.size();i++)q.set(z>>i&1?E[i].first:E[i].second);if(find(O.begin(),O.end(),q)==O.end())O.push_back(q);}
 vector<B>M;for(auto q:O){bool nonmin=false;for(auto t:O)if(q!=t&&(t&~q).none())nonmin=true;if(!nonmin)M.push_back(q);}P.push_back({A,M});}
 long long pair=0,cases=0,cap99=0,naive=0,passed=0;auto start=chrono::steady_clock::now();int sec=atoi(argv[1]);
 for(int a=0;a<(int)P.size();a++)for(int b=a;b<(int)P.size();b++){pair++;
  for(auto o:P[a].omit)for(auto t:P[b].omit){cases++;B L=P[a].W&~(o|t),R=P[b].W&~(o|t),C=L&R;L&=~C;R&=~C;B U=L|R|C;
   Match m=match(L,R);int cap=U.count()-m.e.size();assert(cap<=99);if(cap!=99)continue;cap99++;
   B unmatched=U;for(auto [x,y]:m.e){unmatched.reset(x);unmatched.reset(y);}
   // Outside original two-parent union; parent-union itself already max99.
   B Q=all&~(P[a].W|P[b].W);naive+=Q.count();
   for(int x:bits(unmatched))Q&=~K[x];
   for(auto [x,y]:m.e)Q&=~(K[x]&K[y]);
   passed+=Q.count();
   for(int w:bits(Q)){assert((C&K[w]).none());B LL=L&~K[w],RR=R&~K[w];Match z=match(LL,RR);B S=z.independent|C;if(S.count()==99){S.set(w);assert(S.count()==100);for(int x:bits(S))assert(!(K[x]&S).any());cout<<"ACTUAL100 VERIFIED parents "<<a<<" "<<b<<" outside "<<w<<endl;ofstream f("/tmp/a373-near-pair-plus-one-ANSWER.txt");for(int x:bits(S))f<<x<<" ";f<<"\n";return 0;}}
  }
  if((pair&127)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>sec){cout<<"CAP pairs "<<pair<<" cases "<<cases<<" cap99 "<<cap99<<" naive outsiders "<<naive<<" survivors "<<passed<<endl;return 0;}
 }
 cout<<"END pairs "<<pair<<" cases "<<cases<<" cap99 "<<cap99<<" naive outsiders "<<naive<<" survivors "<<passed<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
