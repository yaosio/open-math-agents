// All monomials in the Boolean state coordinates of degree <=k.
// GF(2) vector rank; a conjunction of <=k literals belongs to this space.
using PFU=__uint128_t;
struct PFRank{
 PFU a[128]{};int r=0;
 void put(PFU v){while(v){uint64_t h=v>>64;int p=h?127-__builtin_clzll(h):63-__builtin_clzll((uint64_t)v);if(a[p])v^=a[p];else{a[p]=v;r++;return;}}}
};
static PFU pf[8][128];static bool pfinit=false;
void init_pf(){if(pfinit)return;pfinit=true;for(int k=0;k<=7;k++){int a=0;for(int m=0;m<128;m++)if(__builtin_popcount(m)<=k){PFU p=PFU(1)<<a++;for(int u=0;u<128;u++)if((u&m)==m)pf[k][u]|=p;}}}
int pf_bound(int k,int const*F,int const*H,int*base=nullptr){
 init_pf();PFRank total,early;for(int u=0;u<128;u++)if(F[u]!=255)total.put(pf[k][u]);int rank=total.r;if(base)*base=rank;
 int best=rank-1;for(int b=0;b<best;b++){for(int u=0;u<128;u++)if(H[u]==b)early.put(pf[k][u]);best=min(best,b+rank-early.r);if(early.r==rank)break;}
 return best;
}
// More efficient bucket implementation for repeated use.
int pf_fast(int k,int const*F,int const*H){
 init_pf();PFRank total,early;int next[128],head[128];fill(head,head+128,-1);
 for(int u=0;u<128;u++){if(F[u]!=255)total.put(pf[k][u]);if(H[u]<128){next[u]=head[H[u]];head[H[u]]=u;}}
 int rank=total.r,best=rank-1;for(int b=0;b<best;b++){for(int u=head[b];u!=-1;u=next[u])early.put(pf[k][u]);best=min(best,b+rank-early.r);if(early.r==rank)break;}return best;
}
// Reed-Muller duality over GF(2): degree k and degree 6-k columns
// are orthogonal and dimensions add to 128. Hence for any row subset
// S, rank_k(S)=|S|-R_(6-k)+rank_(6-k)(complement S).
int pf_dim(int k){static int d[]={1,8,29,64,99,120,127,128};return d[k];}
int pf_subset(int k,PFU s){
 init_pf();int count=__builtin_popcountll((uint64_t)s)+__builtin_popcountll((uint64_t)(s>>64));
 if(k==7)return count;
 if(k==6)return min(127,count);
 bool dual=k>3||(k==3&&count>64);int j=dual?6-k:k;PFU a=dual?~s:s;PFRank b;
 while(a){uint64_t low=a;int x=low?__builtin_ctzll(low):64+__builtin_ctzll((uint64_t)(a>>64));a&=a-1;b.put(pf[j][x]);}
 return dual?count-pf_dim(j)+b.r:b.r;
}
int pf_fast_dual(int k,int const*F,int const*H){
 init_pf();PFU S=0;int head[128],next[128],counts[128]={};fill(head,head+128,-1);
 for(int u=0;u<128;u++){if(F[u]!=255)S|=PFU(1)<<u;if(H[u]<128){next[u]=head[H[u]];head[H[u]]=u;counts[H[u]]++;}}
 int rank=pf_subset(k,S),best=rank-1;
 if(k>=6){int done=0;for(int b=0;b<best;b++){done+=counts[b];best=min(best,b+rank-(k==7?done:min(127,done)));}return best;}
 if(k<=3){PFRank early;for(int b=0;b<best;b++){for(int u=head[b];u!=-1;u=next[u])early.put(pf[k][u]);best=min(best,b+rank-early.r);if(early.r==rank)break;}return best;}
 int j=6-k,R=pf_dim(j);PFRank late;int seen=0;
 // Only b<rank-1 matters. Initial complement includes all H depths >=rank-1,
 // and all guaranteed-unreachable states. Then advance backwards.
 for(int u=0;u<128;u++)if(H[u]>=best){seen++;late.put(pf[j][u]);}
 for(int b=best-1;b>=0;b--){int r=128-seen-R+late.r;best=min(best,b+rank-r);for(int u=head[b];u!=-1;u=next[u]){seen++;late.put(pf[j][u]);}}
 return best;
}
