// All 3D ternary projected slices with no complete coordinate line, quotiented
// by the full isometry group S_3 wr S_3. A 100-code has a slice >=12 for every
// five-coordinate projection and choice of two fixed coordinates.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;int F[27][3],lid[27][3],cnt[27],K;
vector<array<U,27>> G;vector<uint64_t> seen(1u<<21,0);uint64_t total[28],orbits[28];ofstream out;
bool mark(U x){auto &w=seen[x>>6];uint64_t b=1ull<<(x&63);if(w&b)return true;w|=b;return false;}
void record(U m,int k){total[k]++;if(mark(m))return;orbits[k]++;for(auto&g:G){U z=0;for(U q=m;q;q&=q-1)z|=g[__builtin_ctz(q)];mark(z);}out<<k<<" "<<m<<"\n";}
void dfs(int i,U m,int k){if(k+27-i<K)return;if(i==27){if(k>=K)record(m,k);return;}dfs(i+1,m,k);for(int j:lid[i])if(cnt[j]==2)return;for(int j:lid[i])cnt[j]++;dfs(i+1,m|(1u<<i),k+1);for(int j:lid[i])cnt[j]--;}
int main(int argc,char**argv){K=atoi(argv[1]);out.open(argv[2]);for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)F[i][j]=x%3,x/=3;for(int k=0;k<3;k++){int n=9*k;for(int j=0;j<3;j++)if(j!=k)n=(n-9*k)*3+F[i][j]+9*k;lid[i][k]=n;}}
 vector<array<int,3>> S;array<int,3> p{0,1,2};do{S.push_back(p);}while(next_permutation(p.begin(),p.end()));
 for(auto q:S)for(auto a:S)for(auto b:S)for(auto c:S){array<U,27> g;for(int i=0;i<27;i++)g[i]=1u<<(9*a[F[i][q[0]]]+3*b[F[i][q[1]]]+c[F[i][q[2]]]);G.push_back(g);}
 dfs(0,0,0);for(int i=K;i<=18;i++)cout<<i<<" labeled "<<total[i]<<" orbits "<<orbits[i]<<"\n";
}
