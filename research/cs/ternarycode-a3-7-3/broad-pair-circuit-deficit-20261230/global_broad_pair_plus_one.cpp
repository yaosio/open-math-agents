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
 for(int j=0;j<n;j++){vector<int>W(99);B A;for(int&x:W)cin>>x,A.set(x);assert(A.count()==99);vector<pair<int,int>>E;for(int i:W)for(int k:W)if(i<k&&K[i][k])E.emplace_back(i,k);if(E.size()>6)continue;
 vector<B>O;for(int z=0;z<(1<<E.size());z++){B q;for(int i=0;i<(int)E.size();i++)q.set(z>>i&1?E[i].first:E[i].second);if(find(O.begin(),O.end(),q)==O.end())O.push_back(q);}
 vector<B>M;for(auto q:O){bool nonmin=false;for(auto t:O)if(q!=t&&(t&~q).none())nonmin=true;if(!nonmin)M.push_back(q);}P.push_back({A,M});}
 long long pairs=0,cases=0,cap99=0,naive=0,pre=0,post=0;auto start=chrono::steady_clock::now();int sec=atoi(argv[1]);
 for(int a=0;a<(int)P.size();a++)for(int b=a;b<(int)P.size();b++){pairs++;
  for(auto o:P[a].omit)for(auto t:P[b].omit){cases++;B L=P[a].W&~(o|t),R=P[b].W&~(o|t),C=L&R;L&=~C;R&=~C;B U=L|R|C;auto V=bits(L),W=bits(R);
   int mate[N],rev[N];for(int v:W)mate[v]=-1;for(int u:V)rev[u]=-1;
   auto aug=[&](auto&&self,int u,B&seen)->bool{B Q=K[u]&R&~seen;for(size_t v=Q._Find_first();v<N;v=Q._Find_next(v)){if(seen[v])continue;seen.set(v);if(mate[v]<0||self(self,mate[v],seen)){mate[v]=u;rev[u]=v;return true;}}return false;};
   for(int u:V){B seen;aug(aug,u,seen);}
   vector<pair<int,int>>M;B unmatched=U,unL=L,unR=R;
   for(int v:W)if(mate[v]>=0){assert(unL[mate[v]]&&K[mate[v]][v]);M.emplace_back(mate[v],v);unmatched.reset(mate[v]);unmatched.reset(v);unL.reset(mate[v]);unR.reset(v);}
   int cap=U.count()-M.size();if(cap>=100){
    B visitL,visitR;queue<int>todo;for(int u:bits(unL)){visitL.set(u);todo.push(u);}
    while(!todo.empty()){int u=todo.front();todo.pop();B q=K[u]&R&~visitR;if(rev[u]>=0)q.reset(rev[u]);for(int v:bits(q)){visitR.set(v);assert(mate[v]>=0);if(!visitL[mate[v]])visitL.set(mate[v]),todo.push(mate[v]);}}
    B S=C|visitL|(R&~visitR);assert(S.count()==size_t(cap));for(int w:bits(S))assert((K[w]&S).none());
    ofstream f("/tmp/a373-broad-pair-union-ANSWER.txt");int z=0;for(int x:bits(S)){if(z++==100)break;array<int,7>b;for(int j=6;j>=0;j--)b[j]=x%3,x/=3;for(int j:b)f<<j;f<<endl;}cout<<"ACTUAL100 VERIFIED union"<<endl;return 0;
   }if(cap!=99)continue;cap99++;
   B Q=all&~(P[a].W|P[b].W);naive+=Q.count();
   for(size_t x=unmatched._Find_first();x<N;x=unmatched._Find_next(x))Q&=~K[x];
   for(auto [x,y]:M)Q&=~(K[x]&K[y]);pre+=Q.count();if(Q.none())continue;
   int m=M.size();vector<vector<int>>g(m);vector<B>T(m);vector<char>forceFalse(m),inq(m);queue<int>q;
   for(int i=0;i<m;i++){
    auto [x,y]=M[i];T[i]=K[y]&Q;if((K[y]&unL).any())T[i]=Q;forceFalse[i]=(K[x]&unR).any();
    for(int j=0;j<m;j++)if(i!=j&&K[x][M[j].second])g[i].push_back(j);
    if(T[i].any())q.push(i),inq[i]=1;
   }
   while(!q.empty()){int i=q.front();q.pop();inq[i]=0;for(int j:g[i]){B z=T[i]&~T[j];if(z.any()){T[j]|=z;if(!inq[j])q.push(j),inq[j]=1;}}}
   B F;for(int i=0;i<m;i++){F|=T[i]&K[M[i].first];if(forceFalse[i])F|=T[i];}Q&=~F;post+=Q.count();
   if(Q.any()){
    int w=Q._Find_first();B S=unmatched;for(int i=0;i<m;i++)S.set(T[i][w]?M[i].first:M[i].second);
    assert(S.count()==99);S.set(w);assert(S.count()==100);for(int x:bits(S))assert((K[x]&S).none());
    cout<<"ACTUAL100 VERIFIED parents "<<a<<" "<<b<<" outside "<<w<<endl;ofstream f("/tmp/a373-broad-pair-plus-one-ANSWER.txt");for(int x:bits(S))f<<x<<" ";f<<"\n";return 0;
   }
  }
  if((pairs&127)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>sec){cout<<"CAP pairs "<<pairs<<" cases "<<cases<<" cap99 "<<cap99<<" naive "<<naive<<" slot survivors "<<pre<<" closure survivors "<<post<<endl;return 0;}
 }
 cout<<"END pairs "<<pairs<<" cases "<<cases<<" cap99 "<<cap99<<" naive "<<naive<<" slot survivors "<<pre<<" closure survivors "<<post<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
