// Independent direct combination enumeration; graph traversal only after local tests.
#include<bits/stdc++.h>
using namespace std; using U=uint32_t; using L=uint64_t;
int d[27][27],v[27][3];U N[27],plane[3][3];L H[13],J[13],tested=0;
int pop(U x){return __builtin_popcount(x);}
int main(){ofstream out("/tmp/a373-full32-layer-path-verify-patterns.txt");for(int i=0;i<27;i++){int j=i;for(int k=2;k>=0;k--){v[i][k]=j%3;j/=3;plane[k][v[i][k]]|=1u<<i;}}
for(int i=0;i<27;i++)for(int j=0;j<27;j++){for(int a=0;a<3;a++)d[i][j]+=v[i][a]!=v[j][a];if(d[i][j]==1)N[i]|=1u<<j;}
for(int n=8;n<=12;n++)for(U q=(1u<<n)-1;q<(1u<<27);){U m=q&-q,z=q+m,next=z+((z^q)/m>>2);tested++;bool ok=true;U r=q;
while(r){int i=__builtin_ctz(r);r&=r-1;if(pop(q&N[i])>2){ok=false;break;}}
if(ok)for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(pop(q&plane[a][b])>6)ok=false;
if(ok){r=q;while(r&&ok){int s=__builtin_ctz(r);U C=1u<<s,F=C;while(F){U G=0;while(F){int i=__builtin_ctz(F);F&=F-1;G|=N[i];}F=G&q&~C;C|=F;}r&=~C;
 // BFS from every vertex with states (vertex, prev, path length), using simple paths.
 U P=C;while(P&&ok){int a=__builtin_ctz(P);P&=P-1;function<void(int,U,int)> walk=[&](int b,U path,int l){if(!ok)return;if(l>=3&&l%3==0&&d[a][b]<=2){ok=false;return;}U A=N[b]&C&~path;while(A){int i=__builtin_ctz(A);A&=A-1;walk(i,path|(1u<<i),l+1);}};walk(a,1u<<a,0);}
 bool cyc=true;P=C;while(P){int i=__builtin_ctz(P);P&=P-1;if(pop(N[i]&C)!=2)cyc=false;}if(cyc&&pop(C)%3)ok=false;
 }}
 if(ok){H[n]++;bool root=!(q&1)&&pop(q&N[0])<=4&&pop(q&plane[0][0])<=5&&pop(q&plane[1][0])<=5&&pop(q&plane[2][0])<=5;if(root)J[n]++;out<<n<<" "<<q<<" "<<root<<"\n";}
 q=next;}
for(int i=8;i<=12;i++)cout<<i<<" "<<H[i]<<" "<<J[i]<<"\n";cerr<<"tested "<<tested<<"\n";
}
