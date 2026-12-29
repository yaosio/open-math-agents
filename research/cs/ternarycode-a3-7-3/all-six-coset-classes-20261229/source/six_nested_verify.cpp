// Independent exact nested replay: literal pair distances; include/exclude
// max-conflict pivot; enumerate every labeled 12-clique and canonicalize
// under actual 9 tail translations; verify all extensions.
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint64_t;int F[243][5],P[13][3],H[7][3],pool[3][54],K[9],D[243][243];W adj[108];U adj5[54],Kmap[9][54];uint64_t nodes,leafcount,repcount,extnodes;bool allok;
int low(W q){U a=q;return a?__builtin_ctzll(a):64+__builtin_ctzll(U(q>>64));}int pc(W q){return __builtin_popcountll(U(q))+__builtin_popcountll(U(q>>64));}
int add5(int a,int b){int x=0;for(int k=0;k<5;k++)x=x*3+(F[a][k]+F[b][k])%3;return x;}
int ub(W p,const W *A){W C[108];int n=0;while(p){int i=low(p);W b=W(1)<<i;p&=~b;int j;for(j=0;j<n;j++)if(!(C[j]&A[i])){C[j]|=b;break;}if(j==n)C[n++]=b;}return n;}
int pivot(W p,const W*A){int at=-1,deg=-1;for(W q=p;q;q&=q-1){int i=low(q),d=pc(p&~A[i]);if(d>deg)at=i,deg=d;}return at;}
bool has(W p,int need,const W*A){nodes++;if(!need)return true;if(pc(p)<need||ub(p,A)<need)return false;int i=pivot(p,A);W b=W(1)<<i;p&=~b;return has(p&A[i],need-1,A)||has(p,need,A);}
W A5[54];
bool extend(U chosen){
 vector<pair<int,int>> V;
 for(int a=1;a<=2;a++)for(int j=0;j<54;j++){int w=pool[a][j];bool ok=true;for(U q=chosen;q;q&=q-1)if(D[w][pool[0][low(q)]]<2){ok=false;break;}if(ok)V.push_back({a,w});}
 int n=V.size();for(int i=0;i<n;i++){adj[i]=0;for(int j=0;j<n;j++)if(D[V[i].second][V[j].second]+(V[i].first!=V[j].first)>=3)adj[i]|=W(1)<<j;}
 nodes=0;bool ok=has((W(1)<<n)-1,22,adj);extnodes+=nodes;return ok;
}
void leaf(U chosen){leafcount++;U best=chosen;for(int k=0;k<9;k++){U z=0;for(U q=chosen;q;q&=q-1)z|=Kmap[k][low(q)];best=min(best,z);}if(chosen!=best)return;repcount++;if(extend(chosen))allok=false;}
void enumcl(U p,int need,U chosen){if(!allok)return;if(!need){leaf(chosen);return;}if(pc(p)<need||ub(p,A5)<need)return;int i=pivot(p,A5);U b=1ull<<i;p&=~b;enumcl(p&adj5[i],need-1,chosen|b);enumcl(p,need,chosen);}
int main(int argc,char**argv){for(int i=0;i<243;i++){int q=i;for(int j=4;j>=0;j--)F[i][j]=q%3,q/=3;}for(int i=0;i<243;i++)for(int j=0;j<243;j++)for(int k=0;k<5;k++)D[i][j]+=F[i][k]!=F[j][k];int z=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){if(!a&&!b&&!c)continue;if((a?a:b?b:c)!=1)continue;P[z][0]=a;P[z][1]=b;P[z++][2]=c;}assert(z==13);
 ifstream in(argv[1]);int h,outer,inner,ncase=0;unsigned mask;uint64_t wantleaf,wantrep;auto t=chrono::steady_clock::now();
 while(in>>h>>mask>>outer>>inner>>wantleaf>>wantrep){for(int i=0;i<7;i++){int a;in>>a;for(int k=0;k<3;k++)H[i][k]=P[a][k];}
  int ns[3]={},ks=0;for(int w=0;w<243;w++){int d[3]={},k=0;for(int j=0;j<7;j++)if(j!=outer&&j!=inner){for(int a=0;a<3;a++)d[a]+=F[w][k]*H[j][a];k++;}if(d[0]%3==0&&d[1]%3==0&&d[2]%3==0)K[ks++]=w;for(int a=0;a<3;a++){int syn=9*((d[0]+a*H[inner][0])%3)+3*((d[1]+a*H[inner][1])%3)+(d[2]+a*H[inner][2])%3;if(mask>>syn&1)pool[a][ns[a]++]=w;}}assert(ks==9&&ns[0]==54&&ns[1]==54&&ns[2]==54);
  int ix[243];fill(ix,ix+243,-1);for(int i=0;i<54;i++)ix[pool[0][i]]=i;
  for(int k=0;k<9;k++)for(int i=0;i<54;i++){int j=ix[add5(pool[0][i],K[k])];assert(j>=0);Kmap[k][i]=1ull<<j;}
  for(int i=0;i<54;i++){adj5[i]=0;for(int j=0;j<54;j++)if(D[pool[0][i]][pool[0][j]]>=3)adj5[i]|=1ull<<j;A5[i]=adj5[i];}
  nodes=0;assert(!has((1ull<<54)-1,13,A5));allok=true;leafcount=repcount=extnodes=0;enumcl((1ull<<54)-1,12,0);assert(allok&&leafcount==wantleaf&&repcount==wantrep);
  cout<<h<<" "<<mask<<" "<<outer<<" "<<inner<<" verified "<<leafcount<<" "<<repcount<<" "<<extnodes<<endl;ncase++;
 }
 cerr<<"independently verified "<<ncase<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
