// Order-five invariant construction search, using bitsets of exact orbit compatibility.
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
unsigned r5(unsigned a){return ((a<<1)&31)|(a>>4);}unsigned rot(unsigned w){unsigned r=0;for(int q=0;q<20;q+=5)r|=r5(w>>q&31)<<q;return r;}
unsigned fixed(int f){unsigned r=0;for(int j=0;j<4;j++)if(f>>j&1)r|=31<<(5*j);return r;}
bool edge(unsigned x,unsigned y){for(int i=0;i<5;i++){if(__builtin_popcount(x^y)<9)return false;y=rot(y);}return true;}
int main(int argc,char**argv){int typ=argc>1?atoi(argv[1]):0,k=argc>2?atoi(argv[2]):8,iterations=argc>3?atoi(argv[3]):50000;uint64_t seed=argc>4?atoll(argv[4]):123;mt19937_64 rng(seed);vector<vector<int>> cases={{0,3,5},{0,3,12},{0,3,13},{0,3},{0},{}};auto F=cases.at(typ);ifstream f("/tmp/a21-order5-orbits.txt");unsigned w;vector<unsigned>v;
while(f>>w){bool ok=true;for(int p:F)if(__builtin_popcount(w^fixed(p))<9)ok=false;if(ok)v.push_back(w);}int n=v.size(),B=(n+63)/64;vector<vector<U>> cache(n);long long built=0;auto row=[&](int x)->const vector<U>&{auto &r=cache[x];if(r.empty()){r.assign(B,0);for(int y=0;y<n;y++)if(x!=y&&edge(v[x],v[y]))r[y/64]|=1ULL<<(y%64);built++;}return r;};
vector<int> chosen(k);vector<int>tabu(n,-1);auto reset=[&]{for(int j=0;j<k;j++){int x;do{x=rng()%n;}while(find(chosen.begin(),chosen.begin()+j,x)!=chosen.begin()+j);chosen[j]=x;}};reset();int best=999,lastImprove=0;auto start=chrono::steady_clock::now();vector<array<U,12>> dp(B);long long resets=0;
for(int it=0;it<iterations;it++){
 vector<int>bad(k);int cost=0;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)if(!edge(v[chosen[i]],v[chosen[j]])){bad[i]++;bad[j]++;cost++;}
 if(cost<best){best=cost;lastImprove=it;cout<<"type="<<typ<<" it="<<it<<" conflicts="<<best<<" rows="<<built<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n"<<flush;ofstream o("a21-binary-code/experiments/order5-best-"+to_string(typ)+"-"+to_string(seed)+".txt");for(int p:F){unsigned a=fixed(p);o<<bitset<21>((a<<1)|__builtin_parity(a))<<"\n";}for(int p:chosen){unsigned a=v[p];for(int j=0;j<5;j++){o<<bitset<21>((a<<1)|__builtin_parity(a))<<"\n";a=rot(a);}}if(best==0)return 0;}
 if(it-lastImprove>4000&&(it%1000)==0){reset();resets++;continue;}
 vector<int>slots;int mx=*max_element(bad.begin(),bad.end());for(int i=0;i<k;i++)if(bad[i]&&(bad[i]==mx||rng()%3==0))slots.push_back(i);int a=slots[rng()%slots.size()];
 // Compute at-most-j incompatible rows using exact word-parallel unions.
 vector<const vector<U>*> rows;for(int j=0;j<k;j++)if(j!=a)rows.push_back(&row(chosen[j]));
 int cap=min(k-1,bad[a]+1);vector<U> mask(B);int level=-1;
 for(int b=0;b<B;b++){auto &d=dp[b];d.fill(~0ULL);for(int j=0;j<k-1;j++){U e=(*rows[j])[b];for(int c=min(cap,j+1);c>=1;c--)d[c]=(d[c]&e)|d[c-1];d[0]&=e;}}
 for(int c=0;c<=cap;c++){long long pop=0;for(int b=0;b<B;b++){U x=dp[b][c];if(b==B-1&&n%64)x&=(1ULL<<(n%64))-1;for(int j=0;j<k;j++)if(chosen[j]/64==b)x&=~(1ULL<<(chosen[j]%64));mask[b]=x;pop+=__builtin_popcountll(x);}if(!pop)continue;int tries=0;while(tries++<24){long long rank=rng()%pop;int b=0;while(rank>=__builtin_popcountll(mask[b]))rank-=__builtin_popcountll(mask[b++]);U x=mask[b];while(rank--)x&=x-1;int z=b*64+__builtin_ctzll(x);if(tabu[z]<it||cost-bad[a]+c<best){tabu[chosen[a]]=it+4+rng()%13;chosen[a]=z;level=c;break;}}if(level>=0)break;}
 if(level<0){tabu[chosen[a]]=it+5;chosen[a]=rng()%n;while(count(chosen.begin(),chosen.end(),chosen[a])>1)chosen[a]=rng()%n;}
 if(it%5000==4999)cout<<"progress type="<<typ<<" it="<<it+1<<" best="<<best<<" rows="<<built<<" resets="<<resets<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n"<<flush;
}
cout<<"DONE type="<<typ<<" best="<<best<<" rows="<<built<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
