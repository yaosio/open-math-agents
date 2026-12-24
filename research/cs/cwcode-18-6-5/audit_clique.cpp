// Regression audit of the exact clique and complete-enumeration routines used in production.
// Tests both against literal exhaustive subsets, including deliberately tight caps.
#define main production_main
#include "glue_third_hybrid.cpp"
#undef main
int main(){
 std::mt19937 rng(20261224);vector<u> pool;for(int i=0;i<65536;i++)if(pc(i)==5)pool.push_back(i);
 long long subsets=0;
 for(int t=0;t<500;t++){
   std::shuffle(pool.begin(),pool.end(),rng);int n=1+rng()%16;vector<u>V(pool.begin(),pool.begin()+n);int best=0,lo=rng()%(n+1),hi=lo+rng()%(n-lo+1);
   set<vector<int>> expected;
   for(int s=0;s<(1<<n);s++){
     subsets++;vector<int>v;bool valid=true;for(int i=0;i<n;i++)if(s>>i&1){for(int j:v)if(pc(V[i]&V[j])>2){valid=false;break;}if(!valid)break;v.push_back(i);}
     if(!valid)continue;best=max(best,int(v.size()));if(int(v.size())>=lo&&int(v.size())<=hi)expected.insert(v);
   }
   MC m;int target=1+rng()%(n+1),got=m.solve(V,target,10000000);assert(!m.abort&&got==min(target,best));
   MC limited;got=limited.solve(V,target,1);assert(got>=min(target,best));
   MCWide wide;assert(wide.solve(V,target,10000000)==min(target,best)&&!wide.abort);MCWide wl;assert(wl.solve(V,target,1)>=min(target,best));
   Enum e;e.run(V,lo,hi,1000000);assert(e.complete);set<vector<int>> actual;for(auto v:e.out){sort(v.begin(),v.end());assert(actual.insert(v).second);}assert(actual==expected);
   Enum ec;ec.run(V,lo,hi,1);assert(!ec.complete||ec.out.size()==expected.size());
 }
 cout<<"500 random graphs; "<<subsets<<" literal subsets; capped and uncapped clique and enumeration checks passed\n";
}
