// Exact maximum independent set in the union of two valid codes:
// conflict graph on the two copies is bipartite (equality is an edge);
// Konig gives optimum |C1|+|C2|-maximum matching.
#include<bits/stdc++.h>
#include<immintrin.h>
using namespace std;int n,d,N;using W=uint16_t;
int dist(W a,W b){unsigned x=a^b;return __builtin_popcount((x|(x>>1))&0x5555);}
vector<W>read(string p){ifstream f(p);string l;vector<W>C;while(f>>l){n=l.size();W w=0;for(int i=0;i<n;i++)w|=(l[i]-'0')<<(2*i);C.push_back(w);}return C;}
void save(vector<W>const&C){for(int i=0;i<(int)C.size();i++)for(int j=0;j<i;j++)assert(dist(C[i],C[j])>=d);ofstream f("answer-"+to_string(n)+"-"+to_string(d)+"-crossover.txt");for(W w:C){for(int i=0;i<n;i++)f<<(w>>(2*i)&3);f<<"\n";}}
int main(int ac,char**av){auto A=read(av[1]);int nn=n;auto B=read(av[2]);assert(n==nn);d=atoi(av[3]);int trials=atoi(av[4]),seed=atoi(av[5]);N=1<<(2*n);assert(A.size()>=B.size());for(auto*C:{&A,&B})for(int i=0;i<(int)C->size();i++)for(int j=0;j<i;j++)assert(dist((*C)[i],(*C)[j])>=d);
 int k=n-d+1,Q=1<<(2*k);vector<unsigned>ms;for(unsigned s=0;s<(1u<<n);s++)if(__builtin_popcount(s)==k){unsigned m=0;for(int i=0;i<n;i++)if(s>>i&1)m|=3u<<(2*i);ms.push_back(m);}vector<int>owner(ms.size()*Q,-1);for(int i=0;i<(int)A.size();i++)for(int j=0;j<(int)ms.size();j++)owner[j*Q+_pext_u32(A[i],ms[j])]=i;
 vector<vector<int>>Bmap(N);for(int w=0;w<N;w++){for(int j=0;j<(int)ms.size();j++){int z=owner[j*Q+_pext_u32(w,ms[j])];if(z>=0)Bmap[w].push_back(z);}sort(Bmap[w].begin(),Bmap[w].end());Bmap[w].erase(unique(Bmap[w].begin(),Bmap[w].end()),Bmap[w].end());}
 vector<W>translations;vector<bool>isb(N);for(auto w:B)isb[w]=true;for(W v:B){W t=B[0]^v;bool ok=true;for(W w:B)if(!isb[w^t]){ok=false;break;}if(ok)translations.push_back(t);}
 vector<bool>done(N);vector<int>shifts;for(int t=0;t<N;t++)if(!done[t]){shifts.push_back(t);for(W v:translations)done[t^v]=true;}
 mt19937 r(seed);shuffle(shifts.begin(),shifts.end(),r);int best=A.size();long long checked=0,quick=0,edge=0,skip=0,nontrivial=0,thirdChecks=0,strong=0;auto t0=chrono::steady_clock::now();
 auto test=[&](vector<W>const&X){
  int M=A.size(),K=X.size();vector<int>ml(M,-1),mr(K,-1),order(K);iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[&](int a,int b){return Bmap[X[a]].size()<Bmap[X[b]].size();});
  auto mix=[&](){
 if(M!=K)return false;
 vector<vector<int>>adj(K),rev(K);for(int i=0;i<K;i++)for(int j:Bmap[X[i]]){int q=ml[j];if(i!=q){adj[i].push_back(q);rev[q].push_back(i);}}
 using Bits=array<uint64_t,8>;
 auto connected=[&](vector<vector<int>>const&G,int banned){vector<bool>S(K);int a=banned==0?1:0;vector<int>Q={a};S[a]=true;for(size_t h=0;h<Q.size();h++)for(int j:G[Q[h]])if(j!=banned&&!S[j]){S[j]=true;Q.push_back(j);}return Q.size()==size_t(K-(banned>=0));};
 vector<int>own(ms.size()*Q,-1);vector<uint8_t>in(N);for(W w:A)in[w]=1;for(int i=0;i<K;i++){in[X[i]]=1;for(int j=0;j<(int)ms.size();j++)own[j*Q+_pext_u32(X[i],ms[j])]=i;}
 // Precompute true/false endpoint masks for every outside word.
 vector<Bits>pos(N),neg(N);vector<int>outside;
 for(int w=0;w<N;w++)if(!in[w]){outside.push_back(w);for(int j:Bmap[w]){int i=ml[j];pos[w][i/64]|=1ULL<<(i%64);}
 for(int j=0;j<(int)ms.size();j++){int p=own[j*Q+_pext_u32(w,ms[j])];if(p>=0)neg[w][p/64]|=1ULL<<(p%64);}}
 auto overlap=[&](Bits const&a,Bits const&b){for(int j=0;j<(K+63)/64;j++)if(a[j]&b[j])return true;return false;};
 auto merge=[&](Bits a,Bits const&b){for(int j=0;j<(K+63)/64;j++)a[j]|=b[j];return a;};
 auto pop=[&](Bits const&a){int v=0;for(int j=0;j<(K+63)/64;j++)v+=__builtin_popcountll(a[j]);return v;};
 // Each parent individually checked for gain with one deletion; if none, a robustly
 // connected implication graph need not be searched at any deletion vertex.
 auto oneRepair=[&](vector<W>const&C,vector<Bits>const&B){vector<vector<int>>g(K);
 for(int w:outside){int ct=pop(B[w]);if(!ct){vector<W>Z=C;Z.push_back(w);save(Z);return true;}if(ct!=1)continue;int p=0;while(!(B[w][p/64]>>(p%64)&1))p++;for(int v:g[p])if(dist(w,v)>=d){vector<W>Z;for(int i=0;i<K;i++)if(i!=p)Z.push_back(C[i]);Z.push_back(w);Z.push_back(v);save(Z);return true;}g[p].push_back(w);}return false;};
 vector<W>Ap;for(int i=0;i<K;i++)Ap.push_back(A[mr[i]]);
 if(oneRepair(Ap,pos)||oneRepair(X,neg)){best=K+1;return true;}
 int articulation=0;
 for(int p=0;p<K;p++){
 if(connected(adj,p)&&connected(rev,p)){strong++;continue;}articulation++;nontrivial++;
 vector<Bits>reach(K);
 for(int i=0;i<K;i++)if(i!=p){reach[i][i/64]|=1ULL<<(i%64);for(int j:adj[i])if(j!=p)reach[i][j/64]|=1ULL<<(j%64);}
 for(int k=0;k<K;k++)if(k!=p)for(int i=0;i<K;i++)if(reach[i][k/64]>>(k%64)&1)reach[i]=merge(reach[i],reach[k]);
 struct Pair{int w;Bits a,b;};vector<Pair>eligible;
 for(int w:outside){thirdChecks++;Bits a{},b=neg[w];b[p/64]&=~(1ULL<<(p%64));for(int j=0;j<(K+63)/64;j++){uint64_t x=pos[w][j];while(x){int i=j*64+__builtin_ctzll(x);if(i!=p)a=merge(a,reach[i]);x&=x-1;}}if(overlap(a,b))continue;
 for(auto const&v:eligible)if(!overlap(a,v.b)&&!overlap(v.a,b)&&dist(w,v.w)>=d){Bits z=merge(a,v.a);vector<W>C;for(int i=0;i<K;i++)if(i!=p)C.push_back(z[i/64]>>(i%64)&1?X[i]:A[mr[i]]);C.push_back(w);C.push_back(v.w);save(C);best=C.size();cout<<"VERIFIED one-pair-deletion mixture plus two words "<<best<<endl;return true;}
 eligible.push_back({w,a,b});
 }
 }
 return false;
 };
 int match=0;for(int i:order)for(int j:Bmap[X[i]])if(ml[j]<0){ml[j]=i;mr[i]=j;match++;break;}checked++;if(match==K){quick++;return mix();}
  vector<int>seen(M);int stamp=0;auto aug=[&](auto&&self,int i)->bool{for(int j:Bmap[X[i]])if(seen[j]!=stamp){seen[j]=stamp;if(ml[j]<0||self(self,ml[j])){ml[j]=i;mr[i]=j;return true;}}return false;};
  for(int i:order)if(mr[i]<0){stamp++;if(aug(aug,i))match++;}
  if(match==K)return mix();
  // Alternating reach from unmatched right-copy vertices yields min cover:
  // choose reached right vertices and unreached left vertices.
  vector<bool>R(K),L(M);vector<int>q;for(int i=0;i<K;i++)if(mr[i]<0){R[i]=true;q.push_back(i);}for(size_t h=0;h<q.size();h++){int i=q[h];for(int j:Bmap[X[i]])if(j!=mr[i]&&!L[j]){L[j]=true;if(ml[j]>=0&&!R[ml[j]]){R[ml[j]]=true;q.push_back(ml[j]);}}}
  vector<W>C;for(int j=0;j<M;j++)if(!L[j])C.push_back(A[j]);for(int i=0;i<K;i++)if(R[i])C.push_back(X[i]);assert(C.size()==size_t(M+K-match));if((int)C.size()>best){best=C.size();cout<<"gain "<<best<<" checked "<<checked<<endl;save(C);return true;}return false;
 };
 bool same=A==B;for(int t:shifts){if(checked>=trials)break;if(same){bool easy=false;for(W v:translations)if(dist(t,v)<d){easy=true;break;}if(easy){skip++;}}
  vector<W>X;for(W w:B)X.push_back(w^t);if(test(X))return 0;}
 // Random affine Hamming isometries preserving each parent's validity.
 for(int q=0;checked<trials;q++){vector<int>p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),r);int pm[8][4];for(int i=0;i<n;i++){iota(pm[i],pm[i]+4,0);shuffle(pm[i],pm[i]+4,r);}vector<W>X;for(W w:B){W x=0;for(int i=0;i<n;i++)x|=pm[i][w>>(2*i)&3]<<(2*p[i]);X.push_back(x);}if(test(X))return 0;}
 cout<<"DONE "<<checked<<" exact two-parent unions quick perfect "<<quick<<" skipped by translation perfect "<<skip<<" distinct shifts "<<shifts.size()<<" strong implication "<<strong<<" nontrivial "<<nontrivial<<" outside words checked "<<thirdChecks<<" best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
