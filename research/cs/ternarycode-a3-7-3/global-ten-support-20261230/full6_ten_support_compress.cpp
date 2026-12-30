// Exact partial support clause compression, given audited excluded ten-cell
// geometry orbits and all surviving/unknown orbits. Condition on count=10.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;
int first(U x){return __builtin_ctz(x);}int pc(U x){return __builtin_popcount(x);}
int P[27][3];vector<array<int,27>>G;
U image(U a,const array<int,27>&g){U b=0;for(;a;a&=a-1)b|=U(1)<<g[first(a)];return b;}
U canon(U a){U m=UINT32_MAX;for(auto&g:G)m=min(m,image(a,g));return m;}
void subsets(U a,int k,U m,unordered_set<U>&out){if(!k){out.insert(m);return;}while(pc(a)>=k){U b=a&-a;a-=b;subsets(a,k-1,m|b,out);}}
int main(){
 for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)P[i][j]=x%3,x/=3;}
 vector<array<int,3>>perms;array<int,3>q{0,1,2};do{perms.push_back(q);}while(next_permutation(q.begin(),q.end()));
 for(auto p:perms)for(auto a:perms)for(auto b:perms)for(auto c:perms){array<int,27>g;for(int i=0;i<27;i++)g[i]=9*a[P[i][p[0]]]+3*b[P[i][p[1]]]+c[P[i][p[2]]];G.push_back(g);}
 int n;cin>>n;vector<U> bad,good;unordered_set<U> allowed,forbidden;
 for(int i=0;i<n;i++){U m;int ex;cin>>m>>ex;(ex?bad:good).push_back(m);for(auto&g:G)(ex?forbidden:allowed).insert(image(m,g));}
 for(U m:forbidden)assert(!allowed.count(m));
 cout<<"literal good/unknown "<<allowed.size()<<" excluded "<<forbidden.size()<<" representatives "<<good.size()<<","<<bad.size()<<endl;
 // Collect candidate minimal subpattern orbits. Test allowed containment by
 // building all literal k-subsets of allowed ten-supports.
 map<U,set<int>> cover;
 for(int k=5;k<=10;k++){
  unordered_set<U> sub;for(U a:allowed)subsets(a,k,0,sub);
  set<U> newcanon;int candidates=0;
  for(int i=0;i<(int)bad.size();i++){
   unordered_set<U> b;subsets(bad[i],k,0,b);
   for(U x:b)if(!sub.count(x)){
    U c=canon(x);cover[c].insert(i);newcanon.insert(c);candidates++;
   }
  }
  cout<<"k "<<k<<" allowed subsets "<<sub.size()<<" forbidden subpatterns in reps "<<candidates<<" new orbits "<<newcanon.size()<<endl;
 }
 // Greedy cover of excluded full-support orbits: candidate cost = literal
 // orbit size. One clause per image, guarded by count>=10.
 vector<int>weights;for(U m:bad){set<U>o;for(auto&g:G)o.insert(image(m,g));weights.push_back(o.size());}
 set<int> remain;for(int i=0;i<(int)bad.size();i++)remain.insert(i);
 vector<U> picked;long long total=0;
 while(!remain.empty()){
  U best=0;double score=-1;int cost=0;set<int> found;
  for(auto&[c,S]:cover){
   set<int> f;int w=0;for(int i:S)if(remain.count(i))f.insert(i),w+=weights[i];if(!w)continue;
   set<U> orb;for(auto&g:G)orb.insert(image(c,g));double z=double(w)/orb.size();
   if(z>score){score=z;best=c;cost=orb.size();found=f;}
  }
  assert(best&&cost);picked.push_back(best);total+=cost;for(int i:found)remain.erase(i);
  cout<<"PICK "<<best<<" size "<<pc(best)<<" orbit "<<cost<<" covers";for(int i:found)cout<<" "<<bad[i];cout<<endl;
 }
 // Independent direct replay against entire literal support universe.
 unordered_set<U> patterns;for(U m:picked)for(auto&g:G)patterns.insert(image(m,g));
 for(U a:allowed)for(U x:patterns)assert((a&x)!=x);
 for(U a:forbidden){bool ok=false;for(U x:patterns)if((a&x)==x){ok=true;break;}assert(ok);}
 cout<<"RESULT picked "<<picked.size()<<" literal conditional clauses "<<patterns.size()<<" original "<<forbidden.size()<<endl;
}
