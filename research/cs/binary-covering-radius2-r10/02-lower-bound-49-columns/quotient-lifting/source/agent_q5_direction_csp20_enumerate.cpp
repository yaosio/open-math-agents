#include <bits/stdc++.h>
using namespace std;using U=uint32_t;const int NP=155;using D=bitset<NP>;using DS=array<D,10>;
int rankL,Q[20],ld[10],slack[32],lowcnt[32],li[20],n[20];vector<pair<int,int>> gp[32];vector<int> pats[32];vector<U>planes;U annih[NP];D contain[32],char1[32],comp0[NP],comp2[NP];D ALL;vector<array<int,NP>> tr;long long nodes=0,leaf=0,capnodes,capleaf;bool stop=false;int bestfix=0;auto start=chrono::steady_clock::now();
inline int first(const D&A){return A._Find_first();}
bool intersect0(const D&A,const D&B){for(int i=A._Find_first();i<NP;i=A._Find_next(i))if((comp0[i]&B).any())return true;return false;}
int minpair(const D&A,const D&B){if(intersect0(A,B))return 0;if(A.count()==1&&A==B)return 5;return 2;}
int minlow(int low,const D&A){return (A&~contain[ld[low]]).any()?0:2;}
int lossmin(int i,int j,const DS&Dom){if(i>=10&&j>=10)return ld[i-10]==ld[j-10]?2:0;if(i>=10)swap(i,j);if(j>=10)return minlow(j-10,Dom[i]);return minpair(Dom[i],Dom[j]);}
bool shrink(D&A,D B,bool&changed){D x=A&B;if(x.none())return false;if(x!=A){A=x;changed=true;}return true;}
bool prop(DS&Dom){
 bool changed=true;
 while(changed){changed=false;
  // Character constraints: propagate forced membership.
  for(int ch=1;ch<32;ch++){
   int ones=0,zeros=0;for(int i=0;i<10;i++){if((Dom[i]&char1[ch]).none())zeros|=1<<i;else if((Dom[i]&~char1[ch]).none())ones|=1<<i;}
   int both=1023,either=0;bool any=false;
   for(int p:pats[ch])if((p&ones)==ones&&!(p&zeros)){any=true;both&=p;either|=p;}
   if(!any)return false;
   for(int i=0;i<10;i++)if(both>>i&1){if(!shrink(Dom[i],char1[ch],changed))return false;}else if(!(either>>i&1)){if(!shrink(Dom[i],~char1[ch],changed))return false;}
  }
  // Every internal difference direction must occur in some fiber.
  for(int d=1;d<32;d++)if(!lowcnt[d]){
   int unique=-1;for(int i=0;i<10;i++)if((Dom[i]&contain[d]).any()){if(unique!=-1){unique=-2;break;}unique=i;}
   if(unique==-1)return false;if(unique>=0&&!shrink(Dom[unique],contain[d],changed))return false;
  }
  // Per quotient matching exact direction-intersection lower bound.
  for(int g=1;g<32;g++){
   int sum=0;vector<int> mins;for(auto[i,j]:gp[g]){int c=lossmin(i,j,Dom);sum+=c;mins.push_back(c);}if(sum>slack[g])return false;
   for(int a=0;a<(int)gp[g].size();a++){auto[i,j]=gp[g][a];if(i>=10&&j>=10)continue;int hi=slack[g]-sum+mins[a];if(hi>=5)continue;if(i>=10)swap(i,j);
    if(j>=10){if(hi<2&&!shrink(Dom[i],~contain[ld[j-10]],changed))return false;}
    else{
     if(hi<2){D A,B;for(int k=Dom[i]._Find_first();k<NP;k=Dom[i]._Find_next(k))if((comp0[k]&Dom[j]).any())A.set(k);if(!shrink(Dom[i],A,changed))return false;for(int k=Dom[j]._Find_first();k<NP;k=Dom[j]._Find_next(k))if((comp0[k]&Dom[i]).any())B.set(k);if(!shrink(Dom[j],B,changed))return false;}
     else if(hi<5){if(Dom[i].count()==1&&!shrink(Dom[j],~Dom[i],changed))return false;if(Dom[j].count()==1&&!shrink(Dom[i],~Dom[j],changed))return false;}
    }
   }
  }
 }
 return true;
}
bool dfs(DS Dom,vector<int> sym){
 if(++nodes>=capnodes){stop=true;return false;}if(!prop(Dom))return false;
 int a=-1,best=NP+1,fix=0;for(int i=0;i<10;i++){int k=Dom[i].count();if(k==1)fix++;else if(k<best)best=k,a=i;}
 if(fix>bestfix){bestfix=fix;cerr<<"fixed "<<fix<<" nodes "<<nodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
 if(a<0){++leaf;if(leaf<=4||leaf%100==0){cout<<"DIRECTIONS "<<leaf<<" ";for(int i=0;i<10;i++)cout<<planes[first(Dom[i])]<<" ";cout<<"| ";for(int d:ld)cout<<d<<" ";cout<<endl;}if(leaf>=capleaf)stop=true;return false;}
 D seen;for(int k=Dom[a]._Find_first();k<NP;k=Dom[a]._Find_next(k))if(!seen[k]){
  DS C=Dom;C[a].reset();C[a].set(k);vector<int> stab;for(int z:sym){seen.set(tr[z][k]);if(tr[z][k]==k)stab.push_back(z);}
  if(dfs(C,stab))return true;if(stop)return false;
 }
 return false;
}
int main(int argc,char**argv){capnodes=atoll(argv[1]);capleaf=atoll(argv[2]);cin>>rankL;assert(rankL>=1&&rankL<=5);for(int&q:Q)cin>>q;for(int&d:ld){cin>>d;++lowcnt[d];}for(int i=0;i<20;i++)n[i]=i<10?3:2;for(int g=1;g<32;g++){int x;cin>>x;while(x--){int p;cin>>p;pats[g].push_back(p);}}
 for(int i=0;i<20;i++)for(int j=0;j<i;j++){int g=Q[i]^Q[j];gp[g].push_back({i,j});slack[g]+=n[i]*n[j];}for(int g=1;g<32;g++)slack[g]-=32;
 set<U>S;for(int x=1;x<32;x++)for(int y=x+1;y<32;y++)S.insert((1u<<x)|(1u<<y)|(1u<<(x^y)));planes.assign(S.begin(),S.end());assert(planes.size()==NP);ALL.set();
 for(int i=0;i<NP;i++){U p=planes[i];for(U x=p;x;x&=x-1)contain[__builtin_ctz(x)].set(i);for(int ch=1;ch<32;ch++){bool ok=true;for(U x=p;x;x&=x-1)if(__builtin_parity(ch&__builtin_ctz(x))){ok=false;break;}if(ok)char1[ch].set(i);}
 for(int j=0;j<NP;j++){if(!(p&planes[j]))comp0[i].set(j);if(i!=j)comp2[i].set(j);}

 }
 // Enumerate all linear automorphisms fixing the low direction span pointwise.
 vector<int> img(5);for(int i=0;i<rankL;i++)img[i]=1<<i;
 function<void(int,U)> gen=[&](int k,U span){
  if(k==5){int map[32]={};for(int v=1;v<32;v++)for(int j=0;j<5;j++)if(v>>j&1)map[v]^=img[j];
   array<int,NP>T;for(int i=0;i<NP;i++){U w=0;for(U x=planes[i];x;x&=x-1)w|=1u<<map[__builtin_ctz(x)];T[i]=lower_bound(planes.begin(),planes.end(),w)-planes.begin();}tr.push_back(T);return;}
  for(int v=1;v<32;v++)if(!(span>>v&1u)){img[k]=v;U sp=span;for(U z=span;z;z&=z-1)sp|=1u<<(__builtin_ctz(z)^v);gen(k+1,sp);}
 };
 gen(rankL,rankL==5?~0u:(1u<<(1<<rankL))-1u); // rank5 handled below (shift32 undefined)
 DS Dom;for(D& d:Dom)d=ALL;vector<int>sy(tr.size());iota(sy.begin(),sy.end(),0);bool found=dfs(Dom,sy);cout<<"done "<<found<<" stop "<<stop<<" nodes "<<nodes<<" leaves "<<leaf<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;

}
