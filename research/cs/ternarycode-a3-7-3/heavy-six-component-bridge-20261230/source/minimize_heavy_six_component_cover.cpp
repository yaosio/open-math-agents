// Necessary compatibility of actual heavy heptads, any connected full6
// uncovered component, and individual covered capacities. No full-code search.
#include<bits/stdc++.h>
using namespace std;using M=__uint128_t;const M F=(M(1)<<81)-1;
int V[81][4],P[27][3],D[27][27];M A[81],B[81];int H[3]={0,4,8};vector<int>U,O;
int pc(M x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int first(M x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
M adj(M x){M p=F;for(;x;x&=x-1)p&=B[first(x)];return p;}
int cap2(M p){if(!p)return 0;for(M x=p;x;x&=x-1)if(p&A[first(x)])return 2;return 1;}
struct Place{array<M,3>s,j;};
struct Comp{int mask;array<int,3>c;};
int main(int ac,char**av){
 int mass=atoi(av[1]),want=79-mass;assert(56<=mass&&mass<=58);
 for(int i=0;i<81;i++){int x=i;for(int j=3;j>=0;j--)V[i][j]=x%3,x/=3;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){int d=0;for(int k=0;k<4;k++)d+=V[i][k]!=V[j][k];if(d>=2)B[i]|=M(1)<<j;if(d>=3)A[i]|=M(1)<<j;}
 for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)P[i][j]=x%3,x/=3;}
 for(int i=0;i<27;i++)for(int j=0;j<27;j++)for(int k=0;k<3;k++)D[i][j]+=P[i][k]!=P[j][k];
 for(int p=0;p<27;p++){if(find(H,H+3,p)!=H+3)continue;bool cov=false;for(int h:H)cov|=D[p][h]==1;(cov?O:U).push_back(p);}assert(U.size()==12&&O.size()==12);
 vector<Comp>C;
 int N[12]={};for(int i=0;i<12;i++)for(int j=0;j<12;j++)if(D[U[i]][U[j]]==1)N[i]|=1<<j;
 for(int m=1;m<4096;m++)if(__builtin_popcount((unsigned)m)>=2){
  int root=__builtin_ctz((unsigned)m),reach=1<<root,todo=reach;
  while(todo){int v=__builtin_ctz((unsigned)todo);todo^=1<<v;int x=N[v]&m&~reach;reach|=x;todo|=x;}
  if(reach!=m)continue;
  array<int,12>col;col.fill(-1);int rr=__builtin_ctz((unsigned)(N[root]&m));col[root]=0;col[rr]=1;
  vector<pair<int,int>>q={{root,rr},{rr,root}};bool ok=true;
  while(!q.empty()&&ok){auto [p,v]=q.back();q.pop_back();for(int x=N[v]&m&~(1<<p);x;x&=x-1){
   int w=__builtin_ctz((unsigned)x),c=3-col[p]-col[v];
   if(col[w]>=0){if(col[w]!=c)ok=false;}else col[w]=c,q.push_back({v,w});
  }}
  if(!ok)continue;
  array<int,3>mask{};
  for(int i=0;i<12;i++)if(m>>i&1){
   assert(col[i]>=0&&col[i]<3);mask[col[i]]|=1<<i;
   for(int j=0;j<i;j++)if((m>>j&1)&&col[i]==col[j]&&D[U[i]][U[j]]<=2)ok=false;
  }
  if(ok)C.push_back({m,mask});
 }
 assert(C.size()==162);sort(C.begin(),C.end(),[](auto a,auto b){return make_pair(__builtin_popcount((unsigned)a.mask),a.mask)<make_pair(__builtin_popcount((unsigned)b.mask),b.mask);});
 vector<vector<int>> S={{0,13,32,51,71,73},{8,21,43,47,58,63},{11,25,28,39,60,77}};
 set<array<M,3>> ps;array<int,4>pi{0,1,2,3};
 do{for(int a=0;a<81;a++)for(int g=0;g<16;g++){
  array<M,3>h{};for(int c=0;c<3;c++)for(int v:S[c]){
   int j=0;for(int k=0;k<4;k++)j=3*j+(V[v][pi[k]]*(1+(g>>k&1))+V[a][k])%3;
   h[c]|=M(1)<<j;
  }
  sort(h.begin(),h.end());do{ps.insert(h);}while(next_permutation(h.begin(),h.end()));
 }}while(next_permutation(pi.begin(),pi.end()));
 vector<Place> L;for(auto s:ps)L.push_back({s,{adj(s[0]),adj(s[1]),adj(s[2])}});
 cout<<"placements "<<L.size()<<" components "<<C.size()<<"\n";
 // Exact forbidden profile set from independent covered-profile replay.
 map<int,set<array<int,12>>> bad;{
  ifstream g("../scratch-cache/heavy-case-covered-profiles"+to_string(mass)+".log");string l;
  while(getline(g,l))if(l.rfind("bad ",0)==0){istringstream s(l);string tag;int c;s>>tag>>c;array<int,12>t;for(int&v:t)s>>v;bad[c].insert(t);}
 }
 ifstream f("../scratch-cache/heavy-triple-covered-capacity-s3-survivors.txt");string line;int cas=0;
 long long tested=0,badmask=0,badprofilemask=0,heavybad=0;
 while(getline(f,line)){
  replace(line.begin(),line.end(),':',' ');istringstream s(line);string tag;int rmax,cmax;s>>tag>>rmax>>cmax;if(cmax<want)continue;
  M hs[3]={};for(int j=0;j<3;j++)for(int k=0;k<7;k++){int b;s>>b;hs[j]|=M(1)<<b;}
  vector<array<int,12>>profiles;array<int,12>t;
  auto gen=[&](auto&&self,int i,int d)->void{if(i==12){if(d)return;int mass=0;for(int j=0;j<12;j++)if(P[O[j]][0]==0)mass+=t[j];if(mass<=rmax&&!bad[cas].count(t))profiles.push_back(t);return;}for(int x=0;x<=2&&x<=d;x++)t[i]=2-x,self(self,i+1,d-x);};
  gen(gen,0,24-want);assert(!profiles.empty());
  array<M,12>up{},op{};for(int i=0;i<12;i++){up[i]=op[i]=F;for(int j=0;j<3;j++){
   int d=D[U[i]][H[j]];if(d==1)up[i]&=adj(hs[j]);if(d==2)up[i]&=~hs[j];
   d=D[O[i]][H[j]];if(d==1)op[i]&=adj(hs[j]);if(d==2)op[i]&=~hs[j];
  }}
  vector<array<int,3>> valid(L.size());
  for(size_t z=0;z<L.size();z++)for(int c=0;c<3;c++)for(int i=0;i<12;i++)if((L[z].s[c]&up[i])==L[z].s[c])valid[z][c]|=1<<i;
  int nbad=0,nhbad=0,npbad=0;
  auto pack=[](auto a){unsigned n=0;for(int i=0;i<12;i++)for(int j=0;j<a[i];j++)n|=1u<<(2*i+j);return n;};
  vector<unsigned>req;for(auto p:profiles)req.push_back(pack(p));
  vector<pair<int,unsigned>>guards;
  auto covered=[&](int mask,unsigned q){for(auto [m,r]:guards)if((m&mask)==m&&(r&q)==r)return true;return false;};
  auto addguard=[&](int mask,unsigned q){
   if(covered(mask,q))return;
   guards.erase(remove_if(guards.begin(),guards.end(),[&](auto g){return (g.first&mask)==mask&&(g.second&q)==q;}),guards.end());
   guards.push_back({mask,q});
  };
  for(auto cm:C){
   vector<char>yes(profiles.size());int left=profiles.size();bool heavyok=false;vector<unsigned>caps;
   for(size_t z=0;z<L.size();z++){
    bool ok=true;for(int c=0;c<3;c++)ok&=(cm.c[c]&valid[z][c])==cm.c[c];if(!ok)continue;
    heavyok=true;auto q=op;
    for(int c=0;c<3;c++)for(int m=cm.c[c];m;m&=m-1){int u=__builtin_ctz((unsigned)m);for(int i=0;i<12;i++){
     int d=D[O[i]][U[u]];if(d==1)q[i]&=L[z].j[c];else if(d==2)q[i]&=~L[z].s[c];
    }}
    array<int,12>cap;for(int i=0;i<12;i++)cap[i]=cap2(q[i]);unsigned cp=pack(cap);
    bool dominated=false;for(unsigned v:caps)if((v&cp)==cp){dominated=true;break;}
    if(!dominated){caps.erase(remove_if(caps.begin(),caps.end(),[&](unsigned v){return (v&cp)==v;}),caps.end());caps.push_back(cp);}
    for(size_t i=0;i<profiles.size();i++)if(!yes[i]&&(cp&req[i])==req[i])yes[i]=1,left--;
    if(!left)break;
   }
   tested++;if(!heavyok)nhbad++;
   if(left==(int)profiles.size()){nbad++;addguard(cm.mask,0);}
   else if(left){
    npbad+=left;
    auto fit=[&](unsigned q){for(unsigned cp:caps)if((cp&q)==q)return true;return false;};
    for(size_t i=0;i<profiles.size();i++)if(!yes[i]&&!covered(cm.mask,req[i])){
     unsigned q=req[i];assert(!fit(q));
     for(int j=0;j<12;j++)for(int k=1;k>=0;k--)if(q>>(2*j+k)&1){
      unsigned r=q^(1u<<(2*j+k));if(fit(r))break;q=r;
     }
     assert(!fit(q));
     for(int j=0;j<12;j++){unsigned x=(q>>(2*j))&3;if(x){unsigned r=q^(1u<<(2*j+(x==3)));assert(fit(r));}}
     addguard(cm.mask,q);
    }
   }
   for(size_t i=0;i<profiles.size();i++)if(!yes[i])assert(covered(cm.mask,req[i]));
  }
  cout<<"minimal guards "<<cas<<" "<<guards.size()<<"\n";
  for(auto [m,q]:guards)cout<<"guard "<<cas<<" "<<m<<" "<<q<<"\n";
  badmask+=nbad;heavybad+=nhbad;badprofilemask+=npbad;cout<<"case "<<cas<<" profiles "<<profiles.size()<<" heavybad "<<nhbad<<" maskbad "<<nbad<<" mixed "<<npbad<<endl;cas++;
 }
 cout<<"TOTAL mass "<<mass<<" cases "<<cas<<" tested case-mask "<<tested<<" heavybad "<<heavybad<<" maskbad "<<badmask<<" mixed "<<badprofilemask<<"\n";
}
