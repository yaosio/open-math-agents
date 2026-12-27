#include<bits/stdc++.h>
using namespace std;
struct Candidate{int a,v;};
int main(int ac,char**av){
 if(ac!=2)return 1;ifstream f(av[1]);vector<int>Q(50);for(auto &x:Q)f>>x;
 int r[512]{};for(int i=0;i<50;i++)for(int j=i+1;j<50;j++)r[Q[i]^Q[j]]++;
 set<vector<int>> sets;long long removals=0,cap=0,pairtests=0,thirdtests=0;
 auto start=chrono::steady_clock::now();
 for(int i=0;i<50;i++)for(int j=i+1;j<50;j++)for(int k=j+1;k<50;k++){
  removals++;
  int c[512]{},rr[512];copy(r,r+512,rr);vector<int>rem;
  for(int l=0;l<50;l++)if(l!=i&&l!=j&&l!=k){c[Q[l]]++;rem.push_back(Q[l]);rr[Q[i]^Q[l]]--;rr[Q[j]^Q[l]]--;rr[Q[k]^Q[l]]--;}
  rr[Q[i]^Q[j]]--;rr[Q[i]^Q[k]]--;rr[Q[j]^Q[k]]--;
  vector<pair<int,int>>ds;int need=0;for(int d=0;d<512;d++){int n=(d?2:1)-rr[d];if(n>0){ds.push_back({d,n});need+=n;}}
  vector<Candidate>C;
  for(int a=0;a<512;a++)if(c[a]<2){int v=0;for(auto [d,n]:ds)v+=min(n,c[a^d]);C.push_back({a,v});}
  sort(C.begin(),C.end(),[](auto a,auto b){return a.v>b.v||(a.v==b.v&&a.a<b.a);});int rank[512];fill(rank,rank+512,9999);for(int z=0;z<(int)C.size();z++)rank[C[z].a]=z;vector<int>occupied1,occupied2;for(int z=0;z<512;z++)if(c[z]){occupied1.push_back(z);if(c[z]>=2)occupied2.push_back(z);}
  if(3*C[0].v+3<need){cap++;continue;}
  for(int a=0;a<(int)C.size();a++){
   if(3*C[a].v+3<need)break;
   int x=C[a].a; 
   for(int b=a;b<(int)C.size();b++){
    if(C[a].v+2*C[b].v+3<need)break;
    int y=C[b].a;if(c[x]+(x==y)>=2)continue;
    pairtests++;
    vector<pair<int,int>>remain;int rest=0;
    for(auto [d,n]:ds){int m=n-c[x^d]-c[y^d]-(d==(x^y));if(m>0){remain.push_back({d,m});rest+=m;}}
    if(rest>C[b].v+2)continue;
    vector<int>last;int d0=-1,m0=0;
    for(auto [d,m]:remain)if(m>m0){d0=d;m0=m;}
    if(d0<0){for(int t=b;t<(int)C.size();t++)if(C[t].v+2>=rest)last.push_back(C[t].a);}
    else{
     if(m0<=2){auto &R=m0==1?occupied1:occupied2;for(int p:R)last.push_back(p^d0);}
     last.push_back(x^d0);last.push_back(y^d0);
    }
    sort(last.begin(),last.end());last.erase(unique(last.begin(),last.end()),last.end());
    for(int z:last){int t=rank[z];if(t<b||t>=(int)C.size()||C[t].v+2<rest)continue;
      if(c[z]+(x==z)+(y==z)>=2)continue;
      // if sorted values equal original removed multiset, state unchanged.
      array<int,3>u{x,y,z},v{Q[i],Q[j],Q[k]};sort(u.begin(),u.end());sort(v.begin(),v.end());if(u==v)continue;
      thirdtests++;bool ok=true;
      for(auto [d,n]:remain)if(c[z^d]+(d==(x^z))+(d==(y^z))<n){ok=false;break;}
      if(!ok)continue;
      vector<int>N=rem;N.push_back(x);N.push_back(y);N.push_back(z);sort(N.begin(),N.end());sets.insert(N);
    }
   }
  }
 }
 cerr<<"removal triples "<<removals<<" cap-pruned "<<cap<<" pair tests "<<pairtests<<" third tests "<<thirdtests<<" projected neighbors "<<sets.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
 for(auto &s:sets){for(auto x:s)cout<<x<<" ";cout<<"\n";}
}
