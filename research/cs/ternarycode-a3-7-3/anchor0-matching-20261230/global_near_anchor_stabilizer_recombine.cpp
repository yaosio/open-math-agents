// Exact positive hunt over relative anchor-preserving isometries.
// All internal conflicts handled via endpoint-cover cases. Matching
// threshold certificate stops as soon as alpha<=99; no heuristic
// exclusion. On positive reconstruct via bipartite min vertex cover.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;using B=bitset<N>;B K[N];
int hd(int a,int b){int d=0;for(int j=0;j<7;j++,a/=3,b/=3)d+=a%3!=b%3;return d;}
vector<int> bits(B x){vector<int>r;for(size_t i=x._Find_first();i<N;i=x._Find_next(i))r.push_back(i);return r;}
struct Parent{B W;vector<B>omit;};
int main(int argc,char**argv){for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(hd(i,j)<3)K[i].set(j),K[j].set(i);int n,g;cin>>n;vector<Parent>P;
for(int j=0;j<n;j++){
 vector<int>W(100);B A;for(int&x:W)cin>>x,A.set(x);assert(A.count()==100);vector<pair<int,int>>E;for(int i:W)for(int k:W)if(i<k&&K[i][k])E.emplace_back(i,k);assert(E.size()<=6);
 vector<B>O;for(int z=0;z<(1<<E.size());z++){B q;for(int i=0;i<(int)E.size();i++)q.set(z>>i&1?E[i].first:E[i].second);if(find(O.begin(),O.end(),q)==O.end())O.push_back(q);}
 vector<B>M;for(auto q:O){bool nonmin=false;for(auto t:O)if(q!=t&&(t&~q).none())nonmin=true;if(!nonmin)M.push_back(q);}P.push_back({A,M});
}
ifstream f(argv[1]);f>>g;vector<vector<int>>maps(g,vector<int>(N));for(auto&T:maps)for(int&x:T)f>>x;
vector<vector<Parent>>V(n);
for(int i=0;i<n;i++)for(auto&T:maps){Parent Q;for(int w:bits(P[i].W))Q.W.set(T[w]);for(auto a:P[i].omit){B q;for(int w:bits(a))q.set(T[w]);Q.omit.push_back(q);}V[i].push_back(move(Q));}
long long pairs=0,cases=0,matched=0;auto start=chrono::steady_clock::now();int secs=atoi(argv[2]);
for(int a=0;a<n;a++)for(int b=a;b<n;b++)for(int k=0;k<g;k++){
 if(argc>3&&a<atoi(argv[3])&&b<atoi(argv[3]))continue;const auto&A=P[a];const auto&C=V[b][k];pairs++;
 for(auto o:A.omit)for(auto t:C.omit){cases++;B L=A.W&~(o|t),R=C.W&~(o|t),common=L&R;L&=~common;R&=~common;int total=L.count()+R.count()+common.count(),need=total-99;
  if(need<=0){matched++;continue;}
  auto left=bits(L),right=bits(R);int mate[N],rev[N];for(int i:right)mate[i]=-1;for(int i:left)rev[i]=-1;int nm=0;
  auto aug=[&](auto&&self,int u,B&seen)->bool{B Q=K[u]&R&~seen;for(size_t v=Q._Find_first();v<N;v=Q._Find_next(v)){if(seen[v])continue;seen.set(v);if(mate[v]<0||self(self,mate[v],seen)){mate[v]=u;rev[u]=v;return true;}}return false;};
  for(int u:left){B seen;if(aug(aug,u,seen))nm++;if(nm>=need)break;}
  B ml,mr;for(int v:right)if(mate[v]>=0){assert(L[mate[v]]&&K[mate[v]][v]&&!ml[mate[v]]);ml.set(mate[v]);mr.set(v);}assert(ml.count()==size_t(nm)&&mr.count()==size_t(nm));
  if(nm>=need){matched++;continue;}
  // All left vertices processed: matching maximum. Recover independent set.
  B vl,vr;queue<int>q;for(int u:left)if(rev[u]<0)vl.set(u),q.push(u);
  while(!q.empty()){int u=q.front();q.pop();B Z=K[u]&R&~vr;if(rev[u]>=0)Z.reset(rev[u]);for(int v:bits(Z)){vr.set(v);assert(mate[v]>=0);if(!vl[mate[v]])vl.set(mate[v]),q.push(mate[v]);}}
  B S=common|vl|(R&~vr);assert(S.count()==size_t(total-nm)&&S.count()>=100);for(int w:bits(S))assert((K[w]&S).none());cout<<"ACTUAL100 VERIFIED "<<a<<" "<<b<<" transform "<<k<<" size "<<S.count()<<endl;ofstream o("/tmp/a373-anchor0-stabilizer-ANSWER.txt");int z=0;for(int w:bits(S))if(z++<100)o<<w<<" ";o<<"\n";return 0;
 }
 if((pairs&255)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>secs){cout<<"CAP pairs "<<pairs<<" verified cases "<<matched<<" total cases "<<cases<<endl;return 0;}
}
assert(matched==cases);cout<<"VERIFIED parents "<<n<<" stabilizer "<<g<<" pairs "<<pairs<<" cases "<<cases<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
