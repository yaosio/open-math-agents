// Enumerate all rank3 row spaces (RREF) whose seven parity-check columns
// are nonzero and pairwise nonparallel; measure support of verified 99 seeds.
// Dictionary of row dot-products makes each full matrix cheap.
#include<bits/stdc++.h>
using namespace std;int F[2187][7],p[3],H[3][7],C[3][100][7],N;
unsigned char DOT[3][2187][100];uint64_t hist[3][28],total;int best[3]={28,28,28};array<array<int,7>,3>bm[3];
int encode(int i){int x=0;for(int j=0;j<7;j++)x=3*x+H[i][j];return x;}
int norm(int a,int b,int c){if(!a&&!b&&!c)return 0;int f=a?a:b?b:c;return 9*(a*f%3)+3*(b*f%3)+c*f%3;}
void test(){total++;int a=encode(0),b=encode(1),c=encode(2);
 for(int z=0;z<N;z++){uint32_t mask=0;for(int i=0;i<100;i++)mask|=1u<<(9*DOT[z][a][i]+3*DOT[z][b][i]+DOT[z][c][i]);int k=__builtin_popcount(mask);hist[z][k]++;if(k<=7){cout<<"support7 seed "<<z<<" ";for(int i=0;i<3;i++){for(int j=0;j<7;j++)cout<<H[i][j];cout<<" ";}cout<<"mask "<<mask<<"\n";}if(k<best[z]){best[z]=k;for(int i=0;i<3;i++)for(int j=0;j<7;j++)bm[z][i][j]=H[i][j];}}
}
void dfs(int j,unsigned used){if(j==7){test();return;}for(int i=0;i<3;i++)if(j==p[i]){dfs(j+1,used);return;}
 for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){int d=norm(a,b,c);if(!d||(used>>d&1))continue;if((j<p[0]&&a)||(j<p[1]&&b)||(j<p[2]&&c))continue;H[0][j]=a;H[1][j]=b;H[2][j]=c;dfs(j+1,used|(1u<<d));}}
int main(int argc,char**argv){N=argc-1;assert(N>=1&&N<=3);
 for(int i=0;i<2187;i++){int q=i;for(int j=6;j>=0;j--)F[i][j]=q%3,q/=3;}
 for(int s=0;s<N;s++){ifstream in(argv[s+1]);string w;for(int i=0;i<100;i++){in>>w;assert(w.size()==7);for(int j=0;j<7;j++)C[s][i][j]=w[j]-'0';}for(int i=0;i<100;i++)for(int j=0;j<i;j++){int d=0;for(int k=0;k<7;k++)d+=C[s][i][k]!=C[s][j][k];(void)d;}
 for(int v=0;v<2187;v++)for(int i=0;i<100;i++){int d=0;for(int j=0;j<7;j++)d+=F[v][j]*C[s][i][j];DOT[s][v][i]=d%3;}}
 auto t=chrono::steady_clock::now();
 for(p[0]=0;p[0]<5;p[0]++)for(p[1]=p[0]+1;p[1]<6;p[1]++)for(p[2]=p[1]+1;p[2]<7;p[2]++){memset(H,0,sizeof H);for(int i=0;i<3;i++)H[i][p[i]]=1;dfs(0,(1u<<9)|(1u<<3)|(1u<<1));}
 cout<<"matrices "<<total<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
 for(int s=0;s<N;s++){cout<<"seed "<<s<<" min "<<best[s]<<" matrix ";for(auto r:bm[s]){for(int a:r)cout<<a;cout<<" ";}cout<<"\n";for(int k=0;k<28;k++)if(hist[s][k])cout<<k<<":"<<hist[s][k]<<" ";cout<<"\n";}
}
