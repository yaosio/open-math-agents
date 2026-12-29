// Faster exact occupancy capacity filter; same disjoint resource-group relaxation.
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint32_t;int F[81][4],D[81][81];vector<int>N[81];vector<pair<vector<int>,int>> slices;W bit[81];vector<array<int,81>> G;
int low(W x){uint64_t a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((uint64_t)(x>>64));}int pc(W x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int sum(const int*u,const vector<int>&v){int s=0;for(int i:v)s+=u[i];return s;}
int bound(W S){int base[81],slack[81],U[81];W m1=0,m2=0;
 for(int i=0;i<81;i++)base[i]=(S&bit[i])?3:i==0;
 for(int i=0;i<81;i++){slack[i]=27-7*base[i]-sum(base,N[i]);if(slack[i]<0)return -1;U[i]=base[i]==3?0:min(2-base[i],slack[i]/7);}
 for(int i=0;i<81;i++)for(int j:N[i])U[j]=min(U[j],slack[i]);
 int tot=0;for(int i=0;i<81;i++){tot+=U[i];if(U[i])m1|=bit[i];if(U[i]>1)m2|=bit[i];}
 vector<pair<int,W>> C;
 for(int i=0;i<81;i++){W q=bit[i];for(int j:N[i])q|=bit[j];int sn=sum(U,N[i]),lim=0;for(int k=0;k<=U[i];k++)lim=max(lim,k+min(sn,slack[i]-7*k));int gain=pc(q&m1)+pc(q&m2)-lim;if(gain>0)C.push_back({gain,q&m1});}
 for(auto& [q,c]:slices){int lim=c-sum(base,q);if(lim<0)return -1;int gain=sum(U,q)-lim;if(gain>0){W x=0;for(int i:q)x|=bit[i];C.push_back({gain,x&m1});}}
 stable_sort(C.begin(),C.end(),[](auto&a,auto&b){return a.first>b.first;});W left=m1;for(auto [g,q]:C)if((q&left)==q){tot-=g;left&=~q;}return tot;}
W canonical(W q){W best=q;for(auto&g:G){W z=0;for(W r=q;r;r&=r-1)z|=bit[g[low(r)]];best=min(best,z);}return best;}
int main(int argc,char**argv){int t=atoi(argv[1]);for(int i=0;i<81;i++){bit[i]=W(1)<<i;int j=i;for(int k=3;k>=0;k--)F[i][k]=j%3,j/=3;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){for(int k=0;k<4;k++)D[i][j]+=F[i][k]!=F[j][k];if(D[i][j]==1)N[i].push_back(j);}
 for(int k=1;k<=3;k++)for(int m=1;m<16;m++)if(__builtin_popcount(m)==k){int p=1;for(int i=0;i<k;i++)p*=3;for(int s=0;s<p;s++){vector<int> q;for(int i=0;i<81;i++){int x=s;bool yes=true;for(int j=3;j>=0;j--)if(m>>j&1){if(F[i][j]!=x%3)yes=false;x/=3;}if(yes)q.push_back(i);}slices.push_back({q,k==1?38:k==2?18:9});}}
 array<int,4>p={0,1,2,3};do{for(int m=0;m<16;m++){array<int,81>g;for(int i=0;i<81;i++){int u=0;for(int k=0;k<4;k++)u=3*u+F[i][p[k]]*((m>>k&1)?2:1)%3;g[i]=u;}G.push_back(g);}}while(next_permutation(p.begin(),p.end()));
 string tag="/tmp/a373-full"+to_string(t);ifstream in(tag+"-layer-join-reps.txt");ofstream out(tag+"-extra-screen-fast-reps.txt"),canon(tag+"-extra-screen-isometry.txt");U a,b,c;int w;int n=0,kept=0;uint64_t weighted=0;map<int,uint64_t> hist;set<W> C;auto start=chrono::steady_clock::now();
 while(in>>a>>b>>c>>w){W S=W(a)|(W(b)<<27)|(W(c)<<54);n++;int ub=bound(S);hist[ub]+=w;if(ub>=99-3*t){kept++;weighted+=w;out<<a<<" "<<b<<" "<<c<<" "<<w<<"\n";C.insert(canonical(S));}}
 for(W S:C)canon<<U(S&((W(1)<<27)-1))<<" "<<U((S>>27)&((W(1)<<27)-1))<<" "<<U(S>>54)<<" 1\n";
 cout<<"rows "<<n<<" kept "<<kept<<" weighted "<<weighted<<" canonical "<<C.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;for(auto [i,v]:hist)cout<<i<<":"<<v<<" ";cout<<endl;
}
