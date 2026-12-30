// Exact constructive pair-union plus one or TWO arbitrary outsiders.
// Maximum matching partitions valid two-parent union into slots:
// unmatched singleton or matched edge. An independent set of size
// alpha-l loses at most l slots. Outside chosen words block vertices;
// any singleton blocked or matched edge fully blocked loses one slot.
// Ambient bitset zero/one-loss screen, then joint slot loss for pairs.
// Only survivors invoke fresh matching; positive witnesses checked.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;using B=bitset<N>;B K[N],all;
int hd(int a,int b){int c=0;for(int j=0;j<7;j++,a/=3,b/=3)c+=a%3!=b%3;return c;}
vector<int> bits(B x){vector<int>r;for(size_t i=x._Find_first();i<N;i=x._Find_next(i))r.push_back(i);return r;}
struct Parent{B W;vector<B>omit;};
struct Match{vector<pair<int,int>>e;B independent;};
Match match(const B&L,const B&R,bool witness){int mate[N],rev[N];auto U=bits(L),V=bits(R);for(int u:U)rev[u]=-1;for(int v:V)mate[v]=-1;
 auto aug=[&](auto&&self,int u,B&seen)->bool{B Q=K[u]&R&~seen;for(size_t v=Q._Find_first();v<N;v=Q._Find_next(v)){if(seen[v])continue;seen.set(v);if(mate[v]<0||self(self,mate[v],seen)){mate[v]=u;rev[u]=v;return true;}}return false;};
 for(int u:U){B seen;aug(aug,u,seen);}
 Match m;B used;for(int v:V)if(mate[v]>=0){assert(L[mate[v]]&&K[mate[v]][v]&&!used[mate[v]]);used.set(mate[v]);m.e.emplace_back(mate[v],v);}
 if(!witness)return m;
 B l,r;queue<int>q;for(int u:U)if(rev[u]<0)l.set(u),q.push(u);
 while(!q.empty()){int u=q.front();q.pop();B Z=K[u]&R&~r;if(rev[u]>=0)Z.reset(rev[u]);for(size_t v=Z._Find_first();v<N;v=Z._Find_next(v)){r.set(v);assert(mate[v]>=0);if(!l[mate[v]])l.set(mate[v]),q.push(v);}}
 m.independent=l|(R&~r);assert(m.independent.count()==L.count()+R.count()-m.e.size());return m;
}
int main(int argc,char**argv){for(int i=0;i<N;i++){all.set(i);for(int j=0;j<i;j++)if(hd(i,j)<3)K[i].set(j),K[j].set(i);}int n;cin>>n;vector<Parent>P;
 for(int j=0;j<n;j++){vector<int>W(100);B A;for(int&x:W)cin>>x,A.set(x);assert(A.count()==100);vector<pair<int,int>>E;for(int i:W)for(int k:W)if(i<k&&K[i][k])E.emplace_back(i,k);if(E.size()>6)continue;
 vector<B>O;for(int z=0;z<(1<<E.size());z++){B q;for(int i=0;i<(int)E.size();i++)q.set(z>>i&1?E[i].first:E[i].second);if(find(O.begin(),O.end(),q)==O.end())O.push_back(q);}
 vector<B>M;for(auto q:O){bool nonmin=false;for(auto t:O)if(q!=t&&(t&~q).none())nonmin=true;if(!nonmin)M.push_back(q);}P.push_back({A,M});}
 long long pairs=0,cases=0,cap99=0,cap98=0,naive1=0,naive2=0,cand1=0,cand2individual=0,cand2joint=0,checks=0;auto start=chrono::steady_clock::now();int sec=atoi(argv[1]);
 auto report=[&](string s){cout<<s<<" pairs "<<pairs<<" cases "<<cases<<" cap99 "<<cap99<<" cap98 "<<cap98<<" naive1 "<<naive1<<" naive2 "<<naive2<<" one survivors "<<cand1<<" two individual "<<cand2individual<<" two joint "<<cand2joint<<" matching checks "<<checks<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;};
 for(int a=0;a<(int)P.size();a++)for(int b=a;b<(int)P.size();b++){pairs++;
  for(auto o:P[a].omit)for(auto t:P[b].omit){cases++;B L=P[a].W&~(o|t),R=P[b].W&~(o|t),C=L&R;L&=~C;R&=~C;B U=L|R|C;
   Match m=match(L,R,false);int cap=U.count()-m.e.size();assert(cap<=99);if(cap<98)continue;if(cap==99)cap99++;else cap98++;
   B unmatched=U;for(auto [x,y]:m.e){unmatched.reset(x);unmatched.reset(y);}
   B Q=all&~(P[a].W|P[b].W),zero=Q,one;long long qn=Q.count();if(cap==99)naive1+=qn;naive2+=qn*(qn-1)/2;
   auto step=[&](B bad){one=(one&~bad)|(zero&bad);zero&=~bad;};
   for(size_t x=unmatched._Find_first();x<N;x=unmatched._Find_next(x))step(K[x]);
   for(auto [x,y]:m.e)step(K[x]&K[y]);
   auto verify=[&](B blocked,vector<int>out,int k){
    if((C&blocked).count()>cap-k)return false; // optional safe? handled by exact residual below
    B LL=L&~blocked,RR=R&~blocked,CC=C&~blocked;Match z=match(LL,RR,false);checks++;
    if(LL.count()+RR.count()+CC.count()-z.e.size()<size_t(k))return false;
    z=match(LL,RR,true);B T=z.independent|CC;assert(T.count()>=size_t(k));B S;int j=0;for(int w:bits(T))if(j++<k)S.set(w);for(int w:out)S.set(w);
    assert(S.count()==100);for(int x:bits(S))assert((K[x]&S).none());cout<<"ACTUAL100 VERIFIED parents "<<a<<" "<<b<<" outsiders";for(int w:out)cout<<" "<<w;cout<<endl;ofstream f("/tmp/a373-near-pair-plus-two-ANSWER.txt");for(int x:bits(S))f<<x<<" ";f<<"\n";return true;
   };
   if(cap==99){cand1+=zero.count();for(int w:bits(zero))if(verify(K[w],{w},99))return 0;}
   B E=cap==99?(zero|one):zero;cand2individual+=E.count();int allowance=cap-98;
   for(int x:bits(E))for(int y:bits(E))if(x<y&&!K[x][y]){
    B Z=K[x]|K[y];int loss=(unmatched&Z).count();if(loss>allowance)continue;
    for(auto [u,v]:m.e)if(Z[u]&&Z[v]&&++loss>allowance)break;
    if(loss>allowance)continue;cand2joint++;if(verify(Z,{x,y},98))return 0;
   }
  }
  if((pairs&63)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>sec){report("CAP");return 0;}
 }
 report("END");
}
