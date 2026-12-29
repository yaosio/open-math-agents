// Search abstract no-triple obstruction occurrences in arbitrary projected selections.
// Edge type2 may map distance1 or2 (stronger implies weaker). Nonadjacent pattern
// vertices need not be distinct: a homomorphic image still preserves inconsistency.
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint64_t;int D[243][243],F[243][5];vector<vector<int>> patterns;vector<int>Q;W R[5][100];int Complete[2][100][100];int N;
int low(W x){U a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((U)(x>>64));}int pc(W x){return __builtin_popcountll((U)x)+__builtin_popcountll((U)(x>>64));}
struct Pat{int n;vector<array<int,3>> E;vector<array<int,4>> H;vector<pair<int,int>> pins;};vector<Pat>S;uint64_t nodes,cap;bool capped;vector<W>answer;
W unionR(int k,W q){W a=0;while(q){a|=R[k][low(q)];q&=q-1;}return a;}
bool prop(const Pat&p,vector<W>&A){bool again=true;while(again){again=false;for(auto [k,i,j]:p.E){W a=A[i]&unionR(k,A[j]);W b=A[j]&unionR(k,A[i]);if(!a||!b)return false;if(a!=A[i]||b!=A[j]){again=true;A[i]=a;A[j]=b;}}
 for(auto [k,i,j,l]:p.H){
  // Full ternary-domain propagation when product small; otherwise binary arcs still valid.
  if(pc(A[i])*pc(A[j])>400&&pc(A[i])*pc(A[l])>400&&pc(A[j])*pc(A[l])>400)continue;
  int a=i,b=j,c=l;if(pc(A[a])>pc(A[c]))swap(a,c);if(pc(A[b])>pc(A[c]))swap(b,c);
  W B=0,C=0,D=0;for(W x=A[a];x;x&=x-1){int u=low(x);for(W y=A[b];y;y&=y-1){int v=low(y),w=Complete[k-4][u][v];if(w>=0&&(A[c]&(W(1)<<w))){B|=W(1)<<u;C|=W(1)<<v;D|=W(1)<<w;}}}
  if(!B||!C||!D)return false;if(B!=A[a]||C!=A[b]||D!=A[c]){A[a]=B;A[b]=C;A[c]=D;again=true;}
 }}return true;}
bool dfs(const Pat&p,vector<W>A){if(++nodes>cap){capped=true;return false;}if(!prop(p,A))return false;int k=-1;for(int i=0;i<p.n;i++)if(pc(A[i])>1&&(k<0||pc(A[i])<pc(A[k])))k=i;if(k<0){answer=A;return true;}for(W q=A[k];q;q&=q-1){auto B=A;B[k]=q&-q;if(dfs(p,move(B)))return true;if(capped)return false;}return false;}
void prep(){int ids[243];fill(ids,ids+243,-1);for(int i=0;i<N;i++)ids[Q[i]]=i;memset(R,0,sizeof R);memset(Complete,-1,sizeof Complete);
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){int d=D[Q[i]][Q[j]];W b=W(1)<<j;if(d==1)R[1][i]|=b;if(d>=1&&d<=2)R[2][i]|=b;if(d==2)R[3][i]|=b;if(d==3)R[4][i]|=b;if(d==2||d==3){int w=0;for(int h=0;h<5;h++){int a=F[Q[i]][h],b=F[Q[j]][h];w=w*3+(a==b?a:3-a-b);}if(ids[w]>=0)Complete[d-2][i][j]=ids[w];}}
}
int main(int argc,char**argv){cap=stoull(argv[1]);for(int i=0;i<243;i++){int x=i;for(int j=4;j>=0;j--)F[i][j]=x%3,x/=3;}for(int i=0;i<243;i++)for(int j=0;j<243;j++)for(int h=0;h<5;h++)D[i][j]+=F[i][h]!=F[j][h];
 ifstream in(argc>2?argv[2]:"/tmp/a373-projected-abstract-cores.txt");int n,m;while(in>>n>>m){Pat p;p.n=n;for(int j=0;j<m;j++){int k,a,b,c;in>>k>>a>>b;if(k<=2)p.E.push_back({k,a,b});else if(k==6)p.pins.push_back({a,b});else{in>>c;p.H.push_back({k,a,b,c});int l=k==4?3:4;p.E.push_back({l,a,b});p.E.push_back({l,b,c});p.E.push_back({l,a,c});}}S.push_back(p);}
 int num=0;while(cin>>N){Q.resize(N);for(int&x:Q)cin>>x;prep();int yes=0,no=0,unc=0;uint64_t all=0;auto t=chrono::steady_clock::now();for(int i=0;i<(int)S.size();i++){auto&p=S[i];nodes=0;capped=false;vector<W>A(p.n,(W(1)<<N)-1);bool possible=true;for(auto [v,x]:p.pins){auto it=find(Q.begin(),Q.end(),x);if(it==Q.end()){possible=false;break;}A[v]&=W(1)<<(it-Q.begin());if(!A[v]){possible=false;break;}}bool ok=possible&&dfs(p,move(A));all+=nodes;if(ok){yes++;set<int> image;for(W a:answer)image.insert(Q[low(a)]);cout<<"match "<<num<<" "<<i<<" "<<image.size();for(int z:image)cout<<" "<<z;cout<<"\n";}else if(capped)unc++;else no++;}
 cout<<"case "<<num++<<" yes "<<yes<<" no "<<no<<" cap "<<unc<<" nodes "<<all<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
}
