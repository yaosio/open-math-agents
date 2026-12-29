// Across all live six-syndrome supports of the other projective H classes,
// exact 5D slice target12; if successful test target13 to choose a nested
// 12-cap slice. All 5-column retained matrices span rank3.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;int F[243][5],P[13][3],S[27][3],H[7][3],D[243][243];
struct Projection{array<int,5>ret;vector<int> sy[27];};
U adj[72];int target;uint64_t nodes;int low(U a){uint64_t x=a;return x?__builtin_ctzll(x):64+__builtin_ctzll(uint64_t(a>>64));}int pc(U a){return __builtin_popcountll(uint64_t(a))+__builtin_popcountll(uint64_t(a>>64));}
bool dfs(U q,int need){nodes++;if(!need)return true;if(pc(q)<need)return false;int V[72],C[72],n=0,c=0;U p=q;while(q){c++;U r=q;while(r){int i=low(r);U b=U(1)<<i;r&=~b;q&=~b;r&=~adj[i];V[n]=i;C[n++]=c;}}
 for(int k=n-1;k>=0;k--){if(C[k]<need)return false;int i=V[k];U b=U(1)<<i;if(dfs(p&adj[i],need-1))return true;p&=~b;}return false;}
int main(int argc,char**argv){for(int i=0;i<243;i++){int z=i;for(int k=4;k>=0;k--)F[i][k]=z%3,z/=3;}int nP=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){if(!a&&!b&&!c)continue;int f=a?a:b?b:c;if(f!=1)continue;P[nP][0]=a;P[nP][1]=b;P[nP++][2]=c;}assert(nP==13);
 for(int a=0;a<243;a++)for(int b=0;b<243;b++)for(int k=0;k<5;k++)D[a][b]+=F[a][k]!=F[b][k];
 ifstream in(argv[1]);int h,n;auto t=chrono::steady_clock::now();while(in>>h){string rows[3];for(auto &x:rows)in>>x;for(int i=0;i<7;i++)for(int k=0;k<3;k++)H[i][k]=rows[k][i]-48;in>>n;
 vector<Projection>projs;for(int a=0;a<7;a++)for(int b=a+1;b<7;b++){Projection p;int z=0;for(int j=0;j<7;j++)if(j!=a&&j!=b)p.ret[z++]=j;for(int i=0;i<243;i++){int x[3]={};for(int k=0;k<5;k++)for(int j=0;j<3;j++)x[j]+=F[i][k]*H[p.ret[k]][j];p.sy[9*(x[0]%3)+3*(x[1]%3)+x[2]%3].push_back(i);}for(auto&v:p.sy)assert(v.size()==9);projs.push_back(p);}
 int closed=0,cap12=0,cap13=0;for(int r=0;r<n;r++){unsigned m;in>>m;vector<int>c12;bool excluded=false;int where=-1;uint64_t tot=0;
 for(int j=0;j<21;j++){auto&p=projs[j];vector<int>V;for(unsigned q=m;q;q&=q-1){int k=__builtin_ctz(q);V.insert(V.end(),p.sy[k].begin(),p.sy[k].end());}assert(V.size()==72);
 for(int a=0;a<72;a++){adj[a]=0;for(int b=0;b<72;b++)if(D[V[a]][V[b]]>=3)adj[a]|=1ull<<b;}
 nodes=0;bool ok=dfs((U(1)<<72)-1,12);tot+=nodes;if(!ok){excluded=true;where=j;break;}nodes=0;if(!dfs((U(1)<<72)-1,13))c12.push_back(j);tot+=nodes;}
 if(excluded)closed++;else if(c12.size())cap12++;else cap13++;
 cout<<h<<" "<<m<<" "<<(excluded?11:c12.size()?12:13)<<" "<<where<<" "<<tot<<" "<<c12.size();for(int j:c12)cout<<" "<<j;cout<<"\n";
 }
 cerr<<"H "<<h<<" live "<<n<<" excluded "<<closed<<" cap12 "<<cap12<<" cap13+ "<<cap13<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
}
