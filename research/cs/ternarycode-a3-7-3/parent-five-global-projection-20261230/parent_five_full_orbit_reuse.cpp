// Reuse the exact canonicalizer from this archive. If any fixed 100-prefix
// orbit independently verified UNSAT, every isometric fixed projection is
// unliftable. Do not infer unrestricted global code impossibility.
#define main canonical_main
#include "parent_five_projection_canonical.cpp"
#undef main
int main(int argc,char**argv){
 for(int i=0;i<243;i++){int z=i;for(int j=4;j>=0;j--)F[i][j]=z%3,z/=3;}
 for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)W[i][j]=z%3,z/=3;}
 int n,m,c;cin>>n>>m>>c;vector<array<int,99>>P(n);vector<array<int,5>>T(m);for(auto&a:P)for(auto&x:a)cin>>x;for(auto&a:T)for(auto&x:a)cin>>x;vector<array<int,3>>Z(c);for(auto&a:Z)for(auto&x:a)cin>>x;sort(Z.begin(),Z.end());
 auto key=[&](int p,int t,int x){V.clear();memset(N,0,sizeof N);for(int w:P[p]){int v=0;for(int j:T[t])v=3*v+W[w][j];V.push_back(v);add(v,1);}V.push_back(x);add(x,1);return canonical();};
 unordered_set<M,Hash>bad;long long sources=0;
 for(int k=1;k<argc;k++){ifstream f(argv[k]);int p,t,x;while(f>>p>>t>>x){bad.insert(key(p,t,x));sources++;}}
 cout<<"verified source cases "<<sources<<" distinct orbits "<<bad.size()<<endl;
 int op=-1,ot=-1;long long hits=0;ofstream out("/tmp/a373-parent-five-full-orbit-survivors.txt"),cert("/tmp/a373-parent-five-full-orbit-matches.txt");
 for(auto[p,t,x]:Z){if(p!=op||t!=ot){V.clear();memset(N,0,sizeof N);for(int w:P[p]){int v=0;for(int j:T[t])v=3*v+W[w][j];V.push_back(v);add(v,1);}op=p;ot=t;}V.push_back(x);add(x,1);M q=canonical();add(x,-1);V.pop_back();if(bad.count(q)){hits++;cert<<p<<" "<<t<<" "<<x<<"\n";}else out<<p<<" "<<t<<" "<<x<<"\n";}
 cout<<"END candidates "<<c<<" verified-orbit hits "<<hits<<" survivors "<<c-hits<<endl;
}
