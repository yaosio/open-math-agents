// Independent exact nested replay: literal pair distances; include/exclude
// max-conflict pivot; enumerate every labeled 12-clique and canonicalize
// under actual 9 tail translations; verify all extensions.
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint64_t;int F[243][5],P[13][3],H[7][3],pool[3][63],K[9],D[243][243];W adj[126];U adj5[63],Kmap[9][63];uint64_t nodes,leafcount,repcount,extnodes;bool allok;
int low(W q){U a=q;return a?__builtin_ctzll(a):64+__builtin_ctzll(U(q>>64));}int pc(W q){return __builtin_popcountll(U(q))+__builtin_popcountll(U(q>>64));}
int add5(int a,int b){int x=0;for(int k=0;k<5;k++)x=x*3+(F[a][k]+F[b][k])%3;return x;}
int ub(W p,const W *A){W C[126];int n=0;while(p){int i=low(p);W b=W(1)<<i;p&=~b;int j;for(j=0;j<n;j++)if(!(C[j]&A[i])){C[j]|=b;break;}if(j==n)C[n++]=b;}return n;}
int pivot(W p,const W*A){int at=-1,deg=-1;for(W q=p;q;q&=q-1){int i=low(q),d=pc(p&~A[i]);if(d>deg)at=i,deg=d;}return at;}
bool has(W p,int need,const W*A){nodes++;if(!need)return true;if(pc(p)<need||ub(p,A)<need)return false;int i=pivot(p,A);W b=W(1)<<i;p&=~b;return has(p&A[i],need-1,A)||has(p,need,A);}
W A5[63];

int V9[9][63]; vector<U> cat9[9]; W graph9[9][63];U Kmap9[9][63];int Ktail[9],Hcols[7];vector<U> found;int ncase;
void enum12(U p,int need,U chosen,const W*A){
 if(!need){found.push_back(chosen);return;}
 if(pc(p)<need||ub(p,A)<need)return;int i=pivot(p,A);U b=1ull<<i;p&=~b;enum12(p&U(A[i]),need-1,chosen|b,A);enum12(p,need,chosen,A);
}
int cellcap(int a,U q){for(int k=12;k>0;k--)if(has(q,k,graph9[a]))return k;return 0;}
int rowcap(int *w,U*Q,int upper){
 for(int t=upper;t>=34;t--){
 for(int k=0;k<3;k++){int a=w[k],b=w[(k+1)%3],c=w[(k+2)%3];vector<U>good;for(U r:cat9[a])if((r&Q[a])==r)good.push_back(r);if(good.empty())continue;
  for(int i=0;i<126;i++){adj[i]=0;int x=i<63?V9[b][i]:V9[c][i-63];for(int j=0;j<126;j++){int y=j<63?V9[b][j]:V9[c][j-63];if(D[x][y]+(i/63!=j/63)>=3)adj[i]|=W(1)<<j;}}
  W compat[63];for(int i=0;i<63;i++){compat[i]=0;for(int j=0;j<126;j++){int y=j<63?V9[b][j]:V9[c][j-63];if(D[V9[a][i]][y]>=2)compat[i]|=W(1)<<j;}}
  for(U r:good){W p=W(Q[b])|(W(Q[c])<<63);for(U q=r;q;q&=q-1)p&=compat[low(q)];if(has(p,t-12,adj))return t;}
 }
 }
 return min(upper,33);
}
U canon(U x){U best=x;for(int k=0;k<9;k++){U q=0;for(U s=x;s;s&=s-1)q|=Kmap9[k][low(s)];best=min(best,q);}return best;}
int main(int argc,char**argv){for(int i=0;i<243;i++){int q=i;for(int j=4;j>=0;j--)F[i][j]=q%3,q/=3;}for(int i=0;i<243;i++)for(int j=0;j<243;j++)for(int k=0;k<5;k++)D[i][j]+=F[i][k]!=F[j][k];int z=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){if(!a&&!b&&!c)continue;if((a?a:b?b:c)!=1)continue;P[z][0]=a;P[z][1]=b;P[z++][2]=c;}assert(z==13);
 ifstream in(argv[1]);string tag;int h,a,b;unsigned mask;U anchor,Q[9];int C[9];int n=0,surv=0;map<tuple<int,unsigned,int,int>,pair<int,int>>stats;set<U> canonCat,seen;int last[4]={-1,-1,-1,-1};
 while(in>>tag>>h>>mask>>a>>b>>anchor){assert(tag=="anchor");for(int&i:C)in>>i;Q[0]=anchor;for(int i=1;i<9;i++)in>>Q[i];
  if(last[0]!=h||last[1]!=int(mask)||last[2]!=a||last[3]!=b){
   if(last[0]>=0)assert(seen==canonCat);seen.clear();canonCat.clear();int cols[7]={0,1,2,3,4,5,h==0?6:7};for(int i=0;i<7;i++)for(int k=0;k<3;k++)H[i][k]=P[cols[i]][k];int ns[9]={},ks=0;
   for(int w=0;w<243;w++){int d[3]={},k=0;for(int j=0;j<7;j++)if(j!=a&&j!=b){for(int t=0;t<3;t++)d[t]+=F[w][k]*H[j][t];k++;}if(d[0]%3==0&&d[1]%3==0&&d[2]%3==0)Ktail[ks++]=w;for(int x=0;x<3;x++)for(int y=0;y<3;y++){int syn=9*((d[0]+x*H[a][0]+y*H[b][0])%3)+3*((d[1]+x*H[a][1]+y*H[b][1])%3)+(d[2]+x*H[a][2]+y*H[b][2])%3;int c=3*x+y;if(mask>>syn&1)V9[c][ns[c]++]=w;}}
   assert(ks==9);for(int c=0;c<9;c++){assert(ns[c]==63);for(int i=0;i<63;i++){graph9[c][i]=0;for(int j=0;j<63;j++)if(D[V9[c][i]][V9[c][j]]>=3)graph9[c][i]|=W(1)<<j;}assert(!has((1ull<<63)-1,13,graph9[c]));found.clear();enum12((1ull<<63)-1,12,0,graph9[c]);cat9[c]=found;}
   int ix[243];fill(ix,ix+243,-1);for(int i=0;i<63;i++)ix[V9[0][i]]=i;for(int k=0;k<9;k++)for(int i=0;i<63;i++){int j=ix[add5(V9[0][i],Ktail[k])];assert(j>=0);Kmap9[k][i]=1ull<<j;}
   for(U r:cat9[0])canonCat.insert(canon(r));cerr<<"catalog "<<h<<" "<<mask<<" labeled "<<cat9[0].size()<<" reps "<<canonCat.size()<<endl;last[0]=h;last[1]=mask;last[2]=a;last[3]=b;
  }
  assert(canonCat.count(canon(anchor))&&seen.insert(canon(anchor)).second);
  for(int c=1;c<9;c++){U q=0;for(int i=0;i<63;i++){bool ok=true;for(U r=anchor;r;r&=r-1)if(D[V9[c][i]][V9[0][low(r)]]+(c/3!=0)+(c%3!=0)<3){ok=false;break;}if(ok)q|=1ull<<i;}assert(q==Q[c]);int cap=cellcap(c,q);assert(cap==C[c]);}
  ++n;auto&st=stats[{h,mask,a,b}];st.first++;int row[6]={};bool ok=true;
  for(int dir=0;dir<2&&ok;dir++){int sum=0;for(int v=0;v<3;v++){int w[3];for(int i=0;i<3;i++)w[i]=dir?i*3+v:v*3+i;int upper=C[w[0]]+C[w[1]]+C[w[2]];int cap=rowcap(w,Q,upper);row[3*dir+v]=cap;sum+=cap;}if(sum<100)ok=false;}
  surv+=ok;st.second+=ok;if(ok){cout<<"anchor "<<h<<" "<<mask<<" "<<a<<" "<<b<<" "<<anchor;for(int v:row)cout<<" "<<v;cout<<endl;}
  if(n%20==0)cerr<<"processed "<<n<<" survivors "<<surv<<endl;
 }
 assert(seen==canonCat);for(auto[k,v]:stats){auto[h,m,a,b]=k;cerr<<h<<" "<<m<<" "<<a<<" "<<b<<" total "<<v.first<<" survivors "<<v.second<<endl;}
}
