// Linear matroid transversal feasibility for at most 64 layers,
// rows in GF(2)^64. No pruning without a checked rank-deficit witness.
struct ITResult{bool feasible=true;uint64_t deficient=0;int rank=0;};
ITResult independent_transversal(vector<__uint128_t>const&domains, uint64_t const*rows){
 using U128=__uint128_t;int n=domains.size();assert(n<=64);vector<int>order(n),chosen(n,-1);iota(order.begin(),order.end(),0);
 auto count=[](U128 x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));};
 auto first=[](U128 x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));};
 sort(order.begin(),order.end(),[&](int a,int b){return count(domains[a])<count(domains[b]);});
 uint64_t basis[64]{},expr[64]{};
 auto add=[&](uint64_t v,uint64_t w){while(v){int j=63-__builtin_clzll(v);if(basis[j]){v^=basis[j];w^=expr[j];}else{basis[j]=v;expr[j]=w;return true;}}return false;};
 for(int root:order){
  fill(basis,basis+64,0);fill(expr,expr+64,0);
  for(int i=0;i<n;i++)if(chosen[i]>=0){if(!add(rows[chosen[i]],1ULL<<i))return {true,0,0};}
  int Q[64],h=0,t=0,par[64],via[64];fill(par,par+64,-1);uint64_t seen=1ULL<<root;Q[t++]=root;bool found=false;
  while(h<t&&!found){int i=Q[h++];for(U128 x=domains[i];x;x&=x-1){int v=first(x);uint64_t z=rows[v],w=0;while(z){int p=63-__builtin_clzll(z);if(!basis[p])break;z^=basis[p];w^=expr[p];}
    if(z){chosen[i]=v;while(i!=root){int prev=par[i];chosen[prev]=via[i];i=prev;}found=true;break;}
    for(uint64_t q=w&~seen;q;q&=q-1){int j=__builtin_ctzll(q);seen|=1ULL<<j;par[j]=i;via[j]=v;Q[t++]=j;}
  }}
  if(!found){
   // Verify the actual rank deficit independently of the augment algorithm.
   U128 U=0;for(uint64_t q=seen;q;q&=q-1)U|=domains[__builtin_ctzll(q)];fill(basis,basis+64,0);fill(expr,expr+64,0);int r=0;for(U128 x=U;x;x&=x-1)r+=add(rows[first(x)],0);
   if(r<__builtin_popcountll(seen))return {false,seen,r};
   return {true,0,0}; // defensive: never reject without a rank certificate
  }
 }
 return {true,0,0};
}
