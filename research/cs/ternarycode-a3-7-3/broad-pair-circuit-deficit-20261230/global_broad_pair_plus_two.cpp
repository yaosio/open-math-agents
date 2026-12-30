// Simultaneous two-outsider search using matching-slot omissions and
// monotone implication closure. In alpha99 union, every 98-subset omits
// exactly one slot; alpha98 omits none. For each slot deletion, all
// retained unmatched words fixed; one choice per retained matched edge.
// Cross-conflict implication closure for all ambient outside words via
// bitset triggers. For TWO compatible outsiders, union of true triggers
// must have no false trigger; check by bitset pair filtering.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;using B=bitset<N>;B K[N],all;
int hd(int a,int b){int d=0;for(int j=0;j<7;j++,a/=3,b/=3)d+=a%3!=b%3;return d;}
vector<int> bits(B x){vector<int>r;for(size_t i=x._Find_first();i<N;i=x._Find_next(i))r.push_back(i);return r;}
struct Parent{B W;vector<B>omit;};
int main(int argc,char**argv){for(int i=0;i<N;i++){all.set(i);for(int j=0;j<i;j++)if(hd(i,j)<3)K[i].set(j),K[j].set(i);}int n;cin>>n;vector<Parent>P;
 for(int j=0;j<n;j++){vector<int>W(99);B A;for(int&x:W)cin>>x,A.set(x);assert(A.count()==99);vector<pair<int,int>>E;for(int i:W)for(int k:W)if(i<k&&K[i][k])E.emplace_back(i,k);if(E.size()>6)continue;
 vector<B>O;for(int z=0;z<(1<<E.size());z++){B q;for(int i=0;i<(int)E.size();i++)q.set(z>>i&1?E[i].first:E[i].second);if(find(O.begin(),O.end(),q)==O.end())O.push_back(q);}
 vector<B>M;for(auto q:O){bool nonmin=false;for(auto t:O)if(q!=t&&(t&~q).none())nonmin=true;if(!nonmin)M.push_back(q);}P.push_back({A,M});}
 long long pairs=0,cases=0,cap99=0,cap98=0,slots=0,slotpre=0,indiv=0,joint=0;auto start=chrono::steady_clock::now();int sec=atoi(argv[1]);
 auto report=[&](string label){cout<<label<<" pairs "<<pairs<<" cases "<<cases<<" cap99 "<<cap99<<" cap98 "<<cap98<<" slots "<<slots<<" pre-individual "<<slotpre<<" after-individual "<<indiv<<" pair candidates "<<joint<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;};
 for(int a=0;a<(int)P.size();a++)for(int b=a;b<(int)P.size();b++){pairs++;
  for(auto o:P[a].omit)for(auto t:P[b].omit){cases++;B L=P[a].W&~(o|t),R=P[b].W&~(o|t),C=L&R;L&=~C;R&=~C;B U=L|R|C;auto V=bits(L),W=bits(R);
   int mate[N],rev[N];for(int v:W)mate[v]=-1;for(int u:V)rev[u]=-1;
   auto aug=[&](auto&&self,int u,B&seen)->bool{B Q=K[u]&R&~seen;for(size_t v=Q._Find_first();v<N;v=Q._Find_next(v)){if(seen[v])continue;seen.set(v);if(mate[v]<0||self(self,mate[v],seen)){mate[v]=u;rev[u]=v;return true;}}return false;};
   for(int u:V){B seen;aug(aug,u,seen);}
   vector<pair<int,int>>M;B un=U,unL=L,unR=R;
   for(int v:W)if(mate[v]>=0){assert(unL[mate[v]]&&K[mate[v]][v]);M.emplace_back(mate[v],v);un.reset(mate[v]);un.reset(v);unL.reset(mate[v]);unR.reset(v);}
   int cap=U.count()-M.size();if(cap>=100){
    B visitL,visitR;queue<int>todo;for(int u:bits(unL)){visitL.set(u);todo.push(u);}
    while(!todo.empty()){int u=todo.front();todo.pop();B q=K[u]&R&~visitR;if(rev[u]>=0)q.reset(rev[u]);for(int v:bits(q)){visitR.set(v);assert(mate[v]>=0);if(!visitL[mate[v]])visitL.set(mate[v]),todo.push(mate[v]);}}
    B S=C|visitL|(R&~visitR);assert(S.count()==size_t(cap));for(int w:bits(S))assert((K[w]&S).none());
    ofstream f("/tmp/a373-broad-pair-union-ANSWER.txt");int z=0;for(int x:bits(S)){if(z++==100)break;array<int,7>b;for(int j=6;j>=0;j--)b[j]=x%3,x/=3;for(int j:b)f<<j;f<<endl;}cout<<"ACTUAL100 VERIFIED union"<<endl;return 0;
   }if(cap<98)continue;if(cap==99)cap99++;else cap98++;
   int m=M.size();vector<int>single=bits(un);vector<B>loss;for(int w:single)loss.push_back(K[w]);for(auto [u,v]:M)loss.push_back(K[u]&K[v]);assert(loss.size()==size_t(cap));
   B Q0=all&~(P[a].W|P[b].W),zero=Q0,one;
   for(auto z:loss){one=(one&~z)|(zero&z);zero&=~z;}
   // Implication edges unchanged by deleting a slot; omit node when needed.
   vector<vector<int>>g(m);for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(i!=j&&K[M[i].first][M[j].second])g[i].push_back(j);
   int first=cap==99?0:-1,last=cap==99?cap:0;
   for(int s=first;s<last;s++){
    B Q=zero;if(s>=0)Q|=one&loss[s];if(Q.count()<2)continue;slots++;slotpre+=Q.count();
    B ul=unL,ur=unR,un0=un;int omit=-1;
    if(s>=0){if(s<(int)single.size()){int w=single[s];ul.reset(w);ur.reset(w);un0.reset(w);}else omit=s-single.size();}
    vector<B>T(m),F(m);vector<char>inq(m);queue<int>q;
    for(int i=0;i<m;i++)if(i!=omit){auto [x,y]=M[i];T[i]=K[y]&Q;F[i]=K[x]&Q;if((K[y]&ul).any())T[i]=Q;if((K[x]&ur).any())F[i]=Q;if(T[i].any())q.push(i),inq[i]=1;}
    while(!q.empty()){int i=q.front();q.pop();inq[i]=0;for(int j:g[i])if(j!=omit){B z=T[i]&~T[j];if(z.any()){T[j]|=z;if(!inq[j])q.push(j),inq[j]=1;}}}
    B bad;for(int i=0;i<m;i++)if(i!=omit)bad|=T[i]&F[i];Q&=~bad;indiv+=Q.count();if(Q.count()<2)continue;
    for(size_t x=Q._Find_first();x<N;x=Q._Find_next(x)){
     B Y=Q&~K[x];Y.reset(x);
     for(int i=0;i<m&&Y.any();i++)if(i!=omit){if(T[i][x])Y&=~F[i];if(F[i][x])Y&=~T[i];}
     if(!Y.any())continue;joint+=Y.count();int y=Y._Find_first();B S=un0;
     for(int i=0;i<m;i++)if(i!=omit)S.set(T[i][x]||T[i][y]?M[i].first:M[i].second);
     assert(S.count()==98);S.set(x);S.set(y);assert(S.count()==100);for(int w:bits(S))assert((K[w]&S).none());cout<<"ACTUAL100 VERIFIED parents "<<a<<" "<<b<<" outsiders "<<x<<" "<<y<<" slot "<<s<<endl;ofstream f("/tmp/a373-broad-pair-plus-two-ANSWER.txt");for(int w:bits(S))f<<w<<" ";f<<"\n";return 0;
    }
   }
  }
  if((pairs&63)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>sec){report("CAP");return 0;}
 }
 report("END");
}
