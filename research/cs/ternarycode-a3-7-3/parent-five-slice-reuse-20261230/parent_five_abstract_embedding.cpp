// Search injective embeddings of independently verified abstract E1/E2
// obstructions in candidate 5-prefix100 sets. E1 requires host d1, E2
// host d1 or d2. Nonedges unconstrained. Injectivity is optional for
// soundness, useful for degree filtering. Any occurrence must contain
// the added point because the parent99 is colorable. Capped searches never cut.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;int D[243][243],F[243][5],W[2187][7];
struct Pat{int n;vector<array<int,3>>E;vector<int>d1,dt;};vector<Pat>S;
U R[3][100],all;int cap,nodes;bool capped;vector<U>ans;
int pc(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int low(U x){uint64_t a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((uint64_t)(x>>64));}
U join(int k,U q){U a=0;while(q){a|=R[k][low(q)];q&=q-1;}return a;}
bool prop(const Pat&p,vector<U>&A){
 bool change=true;while(change){change=false;U single=0;
  for(U a:A){if(!a)return false;if(pc(a)==1){if(single&a)return false;single|=a;}}
  for(U&a:A)if(pc(a)>1){U b=a&~single;if(!b)return false;if(b!=a){a=b;change=true;}}
  for(auto[k,i,j]:p.E){U a=A[i]&join(k,A[j]),b=A[j]&join(k,A[i]);if(!a||!b)return false;if(a!=A[i]||b!=A[j]){A[i]=a;A[j]=b;change=true;}}
 }return true;
}
bool dfs(const Pat&p,vector<U>A){if(++nodes>cap){capped=true;return false;}if(!prop(p,A))return false;int v=-1,bc=101,bd=-1;for(int i=0;i<p.n;i++){int c=pc(A[i]);if(c>1&&(c<bc||(c==bc&&p.dt[i]>bd)))v=i,bc=c,bd=p.dt[i];}if(v<0){ans=A;return true;}
 for(U q=A[v];q;q&=q-1){auto B=A;B[v]=q&-q;if(dfs(p,move(B)))return true;if(capped)return false;}return false;
}
int main(int argc,char**argv){if(argc!=4)return 2;cap=stoi(argv[2]);int lim=stoi(argv[3]);ifstream in(argv[1]);int n,m;while(in>>n>>m){Pat p;p.n=n;p.d1.resize(n);p.dt.resize(n);for(int i=0;i<m;i++){int k,a,b;in>>k>>a>>b;p.E.push_back({k,a,b});p.dt[a]++;p.dt[b]++;if(k==1){p.d1[a]++;p.d1[b]++;}}S.push_back(p);}
 for(int i=0;i<243;i++){int z=i;for(int j=4;j>=0;j--)F[i][j]=z%3,z/=3;}for(int i=0;i<243;i++)for(int j=0;j<243;j++)for(int h=0;h<5;h++)D[i][j]+=F[i][h]!=F[j][h];for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)W[i][j]=z%3;z/=3;}
 int c;cin>>n>>m>>c;vector<array<int,99>>P(n);vector<array<int,5>>T(m);for(auto&a:P)for(auto&x:a)cin>>x;for(auto&a:T)for(auto&x:a)cin>>x;vector<array<int,3>>Z(c);for(auto&a:Z)for(auto&x:a)cin>>x;sort(Z.begin(),Z.end());all=(U(1)<<100)-1;int V[100],oldp=-1,oldt=-1;long long tests=0,hits=0,unk=0,total=0;ofstream cert("/tmp/a373-parent-five-abstract-embedding-matches.txt"),out("/tmp/a373-parent-five-abstract-embedding-survivors.txt");
 for(auto [p,t,x]:Z){if(tests>=lim)break;if(p!=oldp||t!=oldt){for(int i=0;i<99;i++){int z=0;for(int j:T[t])z=3*z+W[P[p][i]][j];V[i]=z;}oldp=p;oldt=t;memset(R,0,sizeof R);for(int i=0;i<99;i++)for(int j=0;j<99;j++)if(i!=j){int d=D[V[i]][V[j]];if(d<=2){R[2][i]|=U(1)<<j;if(d==1)R[1][i]|=U(1)<<j;}}}
  V[99]=x;R[1][99]=R[2][99]=0;for(int i=0;i<99;i++){int d=D[V[i]][x];R[1][i]&=~(U(1)<<99);R[2][i]&=~(U(1)<<99);if(d<=2){R[2][i]|=U(1)<<99;R[2][99]|=U(1)<<i;if(d==1){R[1][i]|=U(1)<<99;R[1][99]|=U(1)<<i;}}}
  bool found=false,unknown=false;for(int s=0;s<(int)S.size()&&!found;s++){auto&q=S[s];vector<U>A(q.n);for(int i=0;i<q.n;i++)for(int j=0;j<100;j++)if(pc(R[1][j])>=q.d1[i]&&pc(R[2][j])>=q.dt[i])A[i]|=U(1)<<j;
   for(int i=0;i<q.n&&!found;i++)if(A[i]>>99&1){auto B=A;B[i]=U(1)<<99;nodes=0;capped=false;bool z=dfs(q,move(B));total+=nodes;if(z){vector<int>image;for(U a:ans)image.push_back(V[low(a)]);for(auto[k,i,j]:q.E)assert(D[image[i]][image[j]]>=1&&D[image[i]][image[j]]<=k);assert(set<int>(image.begin(),image.end()).size()==image.size());cert<<p<<" "<<t<<" "<<x<<" "<<s;for(int a:image)cert<<" "<<a;cert<<"\n";found=true;}else unknown|=capped;}
  }
  tests++;hits+=found;unk+=(!found&&unknown);if(!found)out<<p<<" "<<t<<" "<<x<<"\n";if(tests%100==0)cout<<"tests "<<tests<<" hits "<<hits<<" unknown "<<unk<<" nodes "<<total<<endl;
 }
 cout<<"END tests "<<tests<<" hits "<<hits<<" unknown "<<unk<<" nodes "<<total<<endl;
}
