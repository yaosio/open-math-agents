// Bounded exact edit search; original graph max degree 5.
// Enumerate deletion sets passing necessary freed-port mask.
// For each, a complete graph on available ports is an optimistic relaxation.
// Then enumerate simple added-edge sets at each port, requiring min degree4.
// Only maximal admissible additions need be considered, since adding edges
// cannot increase distances. No global claim outside the edit radius.
#include <bits/stdc++.h>
using namespace std;
using U=__uint128_t;using I=uint64_t;
int n,m,K;vector<pair<int,int>> E,bad;vector<U> A,base,R1,R2,Q;vector<U> masks;vector<vector<U>> req;vector<vector<pair<int,int>>> critical,critical2;
U ALL,extra;U goal,initial;using EB=bitset<256>;vector<EB> inc,bycond;I nodes=0; vector<pair<int,int>> newedges;vector<U> demands;U allowed;int lid[110][110];I bridge_nodes=0,path_nodes=0;bool path_mode=false,port_mode=false;struct HashU{size_t operator()(U x)const{return hash<I>{}((I)x)^(hash<I>{}((I)(x>>64))*0x9e3779b97f4a7c15ULL);}};unordered_set<U,HashU> port_seen;I portskip=0;vector<vector<int>> autos;vector<int> orbit;I weighted=0,canonical_skips=0;
I sets=0,cover=0,essentialbad=0,relaxbad=0,leaves=0,origbad=0,valid=0;vector<int> rem,ports;int cap[110],leftcap[110];
U bit(int x){return U(1)<<x;}
int pop(U x){return __builtin_popcountll((I)x)+__builtin_popcountll((I)(x>>64));}
int low(U x){I l=(I)x;return l?__builtin_ctzll(l):64+__builtin_ctzll((I)(x>>64));}
U expand(U a,const vector<U>& adj){U s=a;while(a){int i=low(a);a&=a-1;s|=adj[i];}return s;}
bool diam(const vector<U>& adj){for(int u=0;u<n;u++){U s=expand(bit(u),adj);s=expand(s,adj);s=expand(s,adj);if(s!=ALL)return false;}return true;}
bool orig(const vector<U>& adj){for(auto [u,v]:bad){U s=expand(bit(u),adj);s=expand(s,adj);if(!(s&(bit(v)|adj[v])))return false;}return true;}
U mask(U f){U x=0;for(int i=0;i<(int)Q.size();i++)if(f&Q[i])x|=bit(i);return x;}
bool found=false;
void leaf(){
  for(int i:ports)if(leftcap[i]>1)return;
  // Only maximal new edge sets.
  for(int i:ports)if(leftcap[i])for(int j:ports)if(j>i&&leftcap[j]&&!(A[i]&bit(j))&&!(base[i]&bit(j)))return;
  leaves++;
  if(!orig(A)){origbad++;return;}
  if(!diam(A))return;
  valid++;found=true;ofstream o("/tmp/degdiam-solution-"+to_string(n)+".txt");
  int edges=0;for(int i=0;i<n;i++)edges+=pop(A[i]);o<<n<<" "<<edges/2<<"\n";
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(A[i]&bit(j))o<<i<<" "<<j<<"\n";
  cout<<"VALID\n"<<flush;
}
void addrec(int at);
void subset(int at,int v,const vector<int>&cand,int j,int need,int residual){
 if(found)return;
 if(!need){int old=leftcap[v];leftcap[v]=residual;addrec(at+1);leftcap[v]=old;return;}
 if((int)cand.size()-j<need)return;
 for(int k=j;k<(int)cand.size();k++){
  int w=cand[k];if(leftcap[w]<=0)continue;
  leftcap[w]--;A[v]|=bit(w);A[w]|=bit(v);
  subset(at,v,cand,k+1,need-1,residual);
  A[v]&=~bit(w);A[w]&=~bit(v);leftcap[w]++;
 }
}
void addrec(int at){
 if(found)return;
 if(at==(int)ports.size()){leaf();return;}
 int v=ports[at],c=leftcap[v];if(!c){addrec(at+1);return;}
 vector<int>cand;
 for(int k=at+1;k<(int)ports.size();k++){int w=ports[k];if(leftcap[w]&&lid[v][w]>=0&&(allowed&bit(lid[v][w]))&&!(A[v]&bit(w)))cand.push_back(w);}
 for(int z=max(0,c-1);z<=c;z++)subset(at,v,cand,0,z,c-z);
}
// Lazy exact path branching for remaining radius-three failures.
// Every possible future completion is a subset of current available edges.
// A missing pair's paths in that relaxation yield a necessary edge set
// (intersection when nonempty, otherwise union). Choose rarest demand.
U path_options(int u,int v,const vector<U>& pot){
 U uni=0,inter=~U(0);bool any=false;
 auto use=[&](initializer_list<int> p){
    int prev=-1,oldnew=0;U t=0;
    for(int x:p){
      if(prev>=0){
        bool fresh=!(A[prev]&bit(x));if(fresh){
          int j=lid[prev][x];assert(j>=0);t|=bit(j);
          if(oldnew&&leftcap[prev]<2)return;
        }
        oldnew=fresh;
      }
      prev=x;
    }
    assert(t);uni|=t;inter&=t;any=true;
 };
 if(pot[u]&bit(v))use({u,v});
 U x=pot[u]&pot[v];while(x){int a=low(x);x&=x-1;use({u,a,v});}
 x=pot[u]&~bit(v);while(x){int a=low(x);x&=x-1;U y=pot[a]&pot[v]&~bit(u);while(y){int b=low(y);y&=y-1;use({u,a,b,v});}}
 return any?(inter?inter:uni):0;
}
void path_search(U avail){
 if(found)return;path_nodes++;
 vector<U> pot=A;U x=avail;
 while(x){int i=low(x);x&=x-1;auto [u,v]=newedges[i];pot[u]|=bit(v);pot[v]|=bit(u);}
 U cand=0;int best=1000;bool miss=false;
 auto consider=[&](int u,int v){
   miss=true;U c=path_options(u,v,pot);int z=pop(c);
   if(z<best){best=z;cand=c;}return z>0;
 };
 for(auto [u,v]:bad){U r=expand(expand(bit(u),A),A);if(!(r&(bit(v)|A[v]))&&!consider(u,v))return;if(best==1)break;}
 if(best!=1){
   int count=0;for(int u=0;u<n;u++){
      U r=expand(expand(expand(bit(u),A),A),A),d=(ALL&~r)&~(bit(u+1)-1);
      while(d){int v=low(d);d&=d-1;if(!consider(u,v))return;if(best==1||++count>=16)break;}
      if(best==1||count>=16)break;
   }
 }
 if(!miss){
   if(!diam(A))return;valid++;found=true;ofstream o("/tmp/degdiam-solution-"+to_string(n)+".txt");int edges=0;for(int i=0;i<n;i++)edges+=pop(A[i]);o<<n<<" "<<edges/2<<"\n";
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(A[i]&bit(j))o<<i<<" "<<j<<"\n";
   cout<<"VALID\n"<<flush;return;
 }
 while(cand){
   int i=low(cand);U b=bit(i);cand&=cand-1;avail&=~b;
   auto [u,v]=newedges[i];assert(leftcap[u]&&leftcap[v]);
   A[u]|=bit(v);A[v]|=bit(u);leftcap[u]--;leftcap[v]--;
   U a=avail;if(!leftcap[u]||!leftcap[v])for(int j=0;j<(int)newedges.size();j++){auto [x,y]=newedges[j];if(!leftcap[x]||!leftcap[y])a&=~bit(j);}
   path_search(a);
   leftcap[u]++;leftcap[v]++;A[u]&=~bit(v);A[v]&=~bit(u);
   if(found)return;
 }
}
void bridge_search(U avail,U chosen){
 if(found)return;bridge_nodes++;
 U cand=0;int best=1000;
 for(U d:demands)if(!(d&chosen)){
   U c=d&avail;int z=pop(c);if(!z)return;if(z<best){best=z;cand=c;}
 }
 if(best==1000){if(path_mode)path_search(avail);else{allowed=avail;addrec(0);}return;}
 while(cand){int i=low(cand);U b=bit(i);cand&=cand-1;avail&=~b;
   auto [u,v]=newedges[i];assert(leftcap[u]&&leftcap[v]);
   A[u]|=bit(v);A[v]|=bit(u);leftcap[u]--;leftcap[v]--;
   U a=avail;
   if(!leftcap[u]||!leftcap[v])for(int j=0;j<(int)newedges.size();j++){
      auto [x,y]=newedges[j];if(!leftcap[x]||!leftcap[y])a&=~bit(j);
   }
   bridge_search(a,chosen|b);
   leftcap[u]++;leftcap[v]++;A[u]&=~bit(v);A[v]&=~bit(u);
 }
}
void process(U F){
 cover++;
 if(!autos.empty()){
    vector<int> r=rem;sort(r.begin(),r.end());int stab=0;
    for(auto &p:autos){
      vector<int> q;for(int e:r)q.push_back(p[e]);sort(q.begin(),q.end());
      if(q<r){canonical_skips++;return;}if(q==r)stab++;
    }
    assert(stab&&autos.size()%stab==0);weighted+=autos.size()/stab;
 }
 else weighted++;
 for(int e:rem)for(auto [u,v]:critical[e]){
    if(F&(bit(u)|bit(v)))continue;
    U x=F&base[u],y=F&base[v];bool ok=false;
    while(x){int a=low(x);x&=x-1;if(y&~base[a]&~bit(a)){ok=true;break;}}
    if(!ok){essentialbad++;return;}
 }
 A=base;fill(cap,cap+n,0);ports.clear();
 for(int i:rem){auto [u,v]=E[i];A[u]&=~bit(v);A[v]&=~bit(u);}
 U copy=F;while(copy){int u=low(copy);copy&=copy-1;ports.push_back(u);cap[u]=leftcap[u]=5-pop(A[u]);}
 vector<U> relax=A;
 for(int u:ports)relax[u]|=F&~bit(u)&~base[u];
 if(!orig(relax)||!diam(relax)){relaxbad++;return;}
 if(port_mode){
   // Once a specific deletion set passes the exact-deletion optimistic
   // screen, consider ALL rewires of the induced available-port set.
   // This strengthens the restriction and permits reuse for identical F.
   if(!port_seen.insert(F).second){portskip++;return;}
   A=base;for(int u:ports){A[u]&=~F;cap[u]=leftcap[u]=5-pop(A[u]);}
 }
 // Each missing pair outside the port set must take exactly one
 // new edge between its old neighbor sets. Reuse the same obligation
 // branching for new edges and prune competing demands with degree caps.
 newedges.clear();memset(lid,-1,sizeof(lid));demands.clear();
 for(int u:ports)for(int v:ports)if(u<v&&(port_mode||!(base[u]&bit(v)))){
   lid[u][v]=lid[v][u]=newedges.size();newedges.push_back({u,v});
 }
 assert(newedges.size()<128);
 for(int u=0;u<n;u++)if(!(F&bit(u))){
   U s=expand(expand(expand(bit(u),A),A),A);
   U miss=(ALL&~s&~F)&~((bit(u+1))-1);
   while(miss){int v=low(miss);miss&=miss-1;U d=0;
     U l=A[u]&F,r=A[v]&F;
     while(l){int a=low(l);l&=l-1;U rr=r;while(rr){int b=low(rr);rr&=rr-1;if(lid[a][b]>=0)d|=bit(lid[a][b]);}}
     if(!d)return;demands.push_back(d);
   }
 }
 sort(demands.begin(),demands.end(),[](U a,U b){return pop(a)<pop(b)||(pop(a)==pop(b)&&a<b);});vector<U> keep;
 for(U d:demands){bool redundant=false;for(U e:keep)if((d&e)==e){redundant=true;break;}if(!redundant)keep.push_back(d);}demands=move(keep);
 bridge_search(bit(newedges.size())-1,0);
}
void rec(int start,int k,U cov,U F){
 if(found)return;
 if(!k){sets++;if(cov==goal)process(F);return;}
 for(int i=start;i<=m-k;i++){rem.push_back(i);auto [u,v]=E[i];rec(i+1,k-1,cov|masks[i],F|bit(u)|bit(v));rem.pop_back();if(found)return;}
}
// Canonical obligation branching: a valid remaining deletion set must
// contain some edge meeting an unsatisfied constraint. Choose the first
// such edge in the set, remove earlier alternatives, then recurse.
// No remaining obligation: enumerate edges in increasing order.
bool bridge_ok(pair<int,int> p,U F){
 auto [u,v]=p;if(F&(bit(u)|bit(v)))return true;
 U x=F&base[u],y=F&base[v];while(x){int a=low(x);x&=x-1;if(y&~base[a]&~bit(a))return true;}return false;
}
void guided(EB avail,int k,U cov,U F,const vector<pair<int,int>>& pending){
 if(found)return;nodes++;
 if((int)avail.count()<k)return;
 if(!k){if(cov==goal&&pending.empty()){sets++;process(F);}return;}
 EB candidate=avail;bool needed=false;
 if(cov!=goal){
   U z=goal&~cov;while(z){int i=low(z);z&=z-1;EB c=avail&bycond[i];if(!needed||c.count()<candidate.count()){candidate=c;needed=true;}if(candidate.none())return;}
 }
 for(auto [u,v]:pending){
   U s=(R1[u]|R1[v])&~F;EB c;
   while(s){int a=low(s);s&=s-1;c|=inc[a];}
   c&=avail;
   if(!needed||c.count()<candidate.count()){candidate=c;needed=true;}
   if(candidate.none())return;
 }
 for(size_t i=candidate._Find_first();i<candidate.size();i=candidate._Find_next(i)){
   avail.reset(i);auto [u,v]=E[i];U G=F|bit(u)|bit(v);
   vector<pair<int,int>> next;
   auto check=[&](const vector<pair<int,int>>& src){
      for(auto p:src)if(!bridge_ok(p,G)){if(k==1)return false;next.push_back(p);}
      return true;
   };
   if(!check(pending)||!check(critical[i]))continue;
   bool ok=true;for(int j:rem)if(!check(critical2[min<int>(i,j)*m+max<int>(i,j)])){ok=false;break;}if(!ok)continue;
   rem.push_back(i);guided(avail,k-1,cov|masks[i],G,next);rem.pop_back();if(found)return;
 }
}
// An ordered canonical prefix: under the subgroup fixing all chosen
// earlier edges, the next edge of the lex-min representative is an
// orbit minimum. Remaining edges must have orbit minima >= it.
// Once stabilizer trivial, switch back to obligation-guided branching.
void canonical_seed(EB avail,int k,U cov,U F,const vector<pair<int,int>>& pending,const vector<int>& group,int depth){
 if(found)return;
 if(!k||group.size()<=1||depth>=3){guided(avail,k,cov,F,pending);return;}
 vector<int> r(m);iota(r.begin(),r.end(),0);
 for(int g:group)for(int i=0;i<m;i++)r[i]=min(r[i],autos[g][i]);
 for(int e=0;e<m;e++)if(avail[e]&&r[e]==e){
   EB a=avail;
   for(int j=0;j<m;j++)if(r[j]<e||j==e)a.reset(j);
   auto [u,v]=E[e];U G=F|bit(u)|bit(v);vector<pair<int,int>> next;
   auto check=[&](const vector<pair<int,int>>& src){for(auto p:src)if(!bridge_ok(p,G)){if(k==1)return false;next.push_back(p);}return true;};
   if(!check(pending)||!check(critical[e]))continue;
   bool ok=true;for(int j:rem)if(!check(critical2[min(e,j)*m+max(e,j)])){ok=false;break;}if(!ok)continue;
   vector<int> stabilizer;for(int g:group)if(autos[g][e]==e)stabilizer.push_back(g);
   rem.push_back(e);canonical_seed(a,k-1,cov|masks[e],G,next,stabilizer,depth+1);rem.pop_back();
   if(found)return;
 }
}
int main(int argc,char**argv){
 K=atoi(argv[1]);path_mode=argc>3;port_mode=argc>6;cin>>n>>m;A.assign(n,0);for(int t=0;t<m;t++){int a,b;cin>>a>>b;E.push_back({a,b});A[a]|=bit(b);A[b]|=bit(a);}
 base=A;ALL=(U(1)<<n)-1;extra=0;R1.resize(n);R2.resize(n);
 for(int i=0;i<n;i++){R1[i]=A[i]|bit(i);R2[i]=expand(R1[i],A);if(pop(A[i])<5)extra|=bit(i);}
 for(int u=0;u<n;u++){U s=expand(R2[u],A);for(int v=u+1;v<n;v++)if(!(s&bit(v))){bad.push_back({u,v});Q.push_back(R2[u]);Q.push_back(R2[v]);Q.push_back(R1[u]|bit(v));Q.push_back(R1[v]|bit(u));}}
 sort(Q.begin(),Q.end());Q.erase(unique(Q.begin(),Q.end()),Q.end());assert(Q.size()<128);
 goal=bit(Q.size())-1;initial=mask(extra);
 for(auto [u,v]:E)masks.push_back(mask(bit(u)|bit(v)));
 // For each original good pair, intersect edge sets over all original
 // simple paths of length <=3. Deleting any common edge forces a new path,
 // so the freed vertices must meet the same necessary neighborhood sets.
 int id[110][110];memset(id,-1,sizeof(id));for(int i=0;i<m;i++){auto [a,b]=E[i];id[a][b]=id[b][a]=i;}
 req.resize(m);critical.resize(m);critical2.resize(m*m);
 for(int u=0;u<n;u++)for(int v=u+1;v<n;v++){
    vector<int> essential;vector<vector<int>> paths;bool any=false;
    auto take=[&](initializer_list<int> p){vector<int> x(p);sort(x.begin(),x.end());paths.push_back(x);if(!any){essential=x;any=true;}else{vector<int> y;set_intersection(essential.begin(),essential.end(),x.begin(),x.end(),back_inserter(y));essential=y;}};
    if(id[u][v]>=0)take({id[u][v]});
    U a=A[u];while(a){int x=low(a);a&=a-1;if(x==v)continue;if(id[x][v]>=0)take({id[u][x],id[x][v]});U b=A[x]&A[v]&~bit(u)&~bit(v);while(b){int y=low(b);b&=b-1;take({id[u][x],id[x][y],id[y][v]});}}
    for(int e:essential){critical[e].push_back({u,v});req[e].push_back(R2[u]);req[e].push_back(R2[v]);req[e].push_back(R1[u]|bit(v));req[e].push_back(R1[v]|bit(u));}
    // Minimal two-edge cuts of the ORIGINAL short-path family.
    // Choose an edge from the first path; intersect the remaining paths.
    set<pair<int,int>> cuts;
    if(!paths.empty())for(int e:paths[0]){
        if(binary_search(essential.begin(),essential.end(),e))continue;
        vector<int> common;bool first=true;
        for(auto &p:paths)if(!binary_search(p.begin(),p.end(),e)){
            if(first){common=p;first=false;}else{vector<int> y;set_intersection(common.begin(),common.end(),p.begin(),p.end(),back_inserter(y));common=y;}
        }
        for(int f:common)if(!binary_search(essential.begin(),essential.end(),f))cuts.insert(minmax(e,f));
    }
    for(auto [e,f]:cuts)critical2[e*m+f].push_back({u,v});

 }
 I totalreq=0;for(auto &r:req){sort(r.begin(),r.end(),[](U a,U b){return pop(a)<pop(b)||(pop(a)==pop(b)&&a<b);});vector<U> keep;for(U x:r){bool redundant=false;for(U y:keep)if((x&y)==y){redundant=true;break;}if(!redundant)keep.push_back(x);}r=move(keep);totalreq+=r.size();}
 I pc=0;for(auto &a:critical2)pc+=a.size();cout<<"essential neighborhood conditions "<<totalreq<<" two-edge critical pairs "<<pc<<endl;

 inc.resize(n);bycond.resize(Q.size());EB avail;for(int i=0;i<m;i++){avail.set(i);auto [u,v]=E[i];inc[u].set(i);inc[v].set(i);for(int j=0;j<(int)Q.size();j++)if(masks[i]>>j&1)bycond[j].set(i);}
 if(argc>4){
   ifstream f(argv[4]);int g,mm;f>>g>>mm;assert(mm==m&&g>0);
   autos.assign(g,vector<int>(m));orbit.resize(m);iota(orbit.begin(),orbit.end(),0);
   for(auto &p:autos){vector<bool> seen(m);for(int i=0;i<m;i++){f>>p[i];assert(0<=p[i]&&p[i]<m&&!seen[p[i]]);seen[p[i]]=true;orbit[i]=min(orbit[i],p[i]);}}
   for(int i=1;i<m;i++)assert(E[i-1]<E[i]);
   cout<<"verified input edge permutations "<<g<<" orbit reps "<<set<int>(orbit.begin(),orbit.end()).size()<<endl;
 }
 auto t=chrono::steady_clock::now();
 for(int k=0;k<=K;k++){
  I s0=sets,c0=cover,e0=essentialbad,r0=relaxbad,l0=leaves,b0=origbad,n0=nodes,br0=bridge_nodes,p0=path_nodes,w0=weighted,sx0=canonical_skips,ps0=portskip;
  if(argc>2){
    vector<pair<int,int>> p;for(auto x:bad)if(!bridge_ok(x,extra))p.push_back(x);
    if(autos.empty()||!k)guided(avail,k,initial,extra,p);
    else if(argc>5&&string(argv[5])=="prefix"){vector<int> g(autos.size());iota(g.begin(),g.end(),0);canonical_seed(avail,k,initial,extra,p,g,0);}

    else for(int e=0;e<m;e++)if(orbit[e]==e){
      EB a=avail;for(int j=0;j<m;j++)if(orbit[j]<e||j==e)a.reset(j);
      auto [u,v]=E[e];U G=extra|bit(u)|bit(v);vector<pair<int,int>> next;
      for(auto x:p)if(!bridge_ok(x,G))next.push_back(x);
      for(auto x:critical[e])if(!bridge_ok(x,G))next.push_back(x);
      rem.push_back(e);guided(a,k-1,initial|masks[e],G,next);rem.pop_back();if(found)break;
    }
  }else rec(0,k,initial,extra);
  double sec=chrono::duration<double>(chrono::steady_clock::now()-t).count();
  cout<<"k "<<k<<" nodes "<<nodes-n0<<" sets "<<sets-s0<<" cover "<<cover-c0<<" weighted "<<weighted-w0<<" port duplicates "<<portskip-ps0<<" canonical skips "<<canonical_skips-sx0<<" essentialbad "<<essentialbad-e0<<" relaxbad "<<relaxbad-r0<<" bridge nodes "<<bridge_nodes-br0<<" path nodes "<<path_nodes-p0<<" maximal leaves "<<leaves-l0<<" orig bad "<<origbad-b0<<" valid "<<valid<<" elapsed "<<sec<<endl;
  if(found)break;
 }
}
