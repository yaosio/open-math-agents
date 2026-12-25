// Exact second-moment lower bound on union of all signed-variable
// permutation and time-reversal images of verified saturation boxes.
// Row intersections are canonical guard subsets, counted by product.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;
using Row=array<unsigned,14>;
int n;vector<vector<int>> permutation_list;unsigned countrow[14][1<<14];
string str(U x){if(!x)return"0";string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
void init(int m){n=m;permutation_list.clear();vector<int>p(n);iota(p.begin(),p.end(),0);do{permutation_list.push_back(p);}while(next_permutation(p.begin(),p.end()));for(int e=0;e<2*n;e++)for(int mask=0;mask<(1<<(2*n));mask++){int c=1;for(int j=0;j<n;j++)if(j!=e/2)c*=1+__builtin_popcount((unsigned)(mask>>(2*j)&3));countrow[e][mask]=c+int((mask>>(e^1))&1);}}
U count(Row const&a){U c=1;for(int e=0;e<2*n;e++)c*=countrow[e][a[e]];return c;}
U intersect(Row const&a,Row const&b){U c=1;for(int e=0;e<2*n;e++)c*=countrow[e][a[e]&b[e]];return c;}
Row reverse_graph(Row const&a){Row b{};for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(a[e]>>p&1)b[e^1]|=1<<(p/2==e/2?e:p);return b;}
Row transform(Row const&a,vector<int>const&p,int mask){int m[14];for(int i=0;i<n;i++)for(int s=0;s<2;s++)m[2*i+s]=2*p[i]+(s^(mask>>i&1));Row b{};for(int e=0;e<2*n;e++){int v=a[e];while(v){int j=__builtin_ctz(v);v&=v-1;b[m[e]]|=1<<m[j];}}return b;}
void bound(vector<Row>const&A){U mass=0;for(auto&a:A)mass+=count(a);vector<vector<U>>I(A.size(),vector<U>(A.size()));U G=2*permutation_list.size()*(1<<n);auto t=chrono::steady_clock::now();
 for(int j=0;j<(int)A.size();j++){auto R=reverse_graph(A[j]);for(auto&p:permutation_list)for(int b=0;b<(1<<n);b++)for(auto a:{A[j],R}){Row c=transform(a,p,b);for(int i=0;i<(int)A.size();i++)I[i][j]+=intersect(A[i],c);}}
 U den=0;for(int i=0;i<(int)A.size();i++){for(int j=0;j<(int)A.size();j++){assert(I[i][j]==I[j][i]);den+=I[i][j];cout<<"intersection sum "<<i<<" "<<j<<" "<<str(I[i][j])<<endl;}}
 cout<<"group "<<str(G)<<" per-transform mass "<<str(mass)<<" intersection denominator "<<str(den)<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
int main(int argc,char**argv){init(7);vector<Row>A;for(int i=1;i<argc;i++){Row a{};ifstream f(argv[i]);int p,e;while(f>>p>>e)a[e]|=1<<p;A.push_back(a);cout<<argv[i]<<" canonical graphs "<<str(count(a))<<endl;}bound(A);}
