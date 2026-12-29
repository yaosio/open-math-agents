// Independent coverage verifier: sum orbit-stabilizer sizes of all distinct canonical layouts.
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint32_t;
int T[81][4],D[81][81];W B[81],N[81];vector<array<int,81>> G;vector<vector<int>> slices[3];
int low(W x){uint64_t a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((uint64_t)(x>>64));}int pop(W x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
bool valid(W s,int t){if(s&1||pop(s)!=t)return false;for(int i=0;i<81;i++){int d=pop(N[i]&s);if(i==0){if(d>4)return false;}else if(s&B[i]){if(3*d+(D[0][i]==1)>6)return false;}else if(d>7)return false;}
 for(W r=s;r;r&=r-1){int a=low(r);for(W q=N[a]&s;q;q&=q-1){int i=low(q),prev=a,len=1;while(true){if(len%3==0&&D[a][i]<3)return false;W x=N[i]&s&~B[prev];if(!x)break;int j=low(x);if(j==a){if((len+1)%3)return false;break;}prev=i;i=j;len++;}}}
 for(int k=1;k<=2;k++)for(auto&q:slices[k]){int c=0;bool zero=false;for(int i:q){c+=(s&B[i])!=0;zero|=i==0;}if(c>(k==1?12:6-zero))return false;}return true;}
int main(int argc,char**argv){int t=atoi(argv[1]);for(int i=0;i<81;i++){B[i]=W(1)<<i;int j=i;for(int k=3;k>=0;k--)T[i][k]=j%3,j/=3;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){for(int k=0;k<4;k++)D[i][j]+=T[i][k]!=T[j][k];if(D[i][j]==1)N[i]|=B[j];}
 for(int m=1;m<16;m++){int k=__builtin_popcount(m);if(k>2)continue;int n=k==1?3:9;for(int a=0;a<n;a++){vector<int>q;for(int i=0;i<81;i++){int j=a;bool ok=true;for(int h=0;h<4;h++)if(m>>h&1){if(T[i][h]!=j%3)ok=false;j/=3;}if(ok)q.push_back(i);}slices[k].push_back(q);}}
 array<int,4>p={0,1,2,3};do{for(int m=0;m<16;m++){array<int,81>g;for(int i=0;i<81;i++){int j=0;for(int k=0;k<4;k++)j=j*3+T[i][p[k]]*((m>>k&1)?2:1)%3;g[i]=j;}G.push_back(g);}}while(next_permutation(p.begin(),p.end()));
 set<W> seen;uint64_t total=0;string tag="/tmp/a373-full"+to_string(t);auto start=chrono::steady_clock::now();
 for(string name:{"-extra-screen-isometry.txt","-orbit-capacity-rejected.txt"}){ifstream in(tag+name);U a,b,c;int weight;uint64_t subtotal=0,n=0;while(in>>a>>b>>c>>weight){W q=W(a)|(W(b)<<27)|(W(c)<<54);assert(valid(q,t));assert(seen.insert(q).second);int stab=0;for(auto&g:G){W z=0;for(W r=q;r;r&=r-1)z|=B[g[low(r)]];assert(z>=q);stab+=z==q;}assert(stab&&384%stab==0);assert(384/stab==weight);subtotal+=384/stab;n++;}
 total+=subtotal;cout<<name<<" count "<<n<<" weighted "<<subtotal<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}cout<<"TOTAL "<<total<<" classes "<<seen.size()<<endl;
}
