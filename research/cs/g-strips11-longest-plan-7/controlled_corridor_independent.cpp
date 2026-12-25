// Independent direct 8-state adjacency BFS verifies corridor qualification counts.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){ifstream f("controlled-corridor-tables.txt");U expect[8],x;for(int g=0;g<8;g++){f>>expect[g];for(int i=0;i<10100;i++)f>>x;}U tot[8]{};
 for(int z=0;z<1000000;z++){int q=z,v[6],w[6];U W=1;for(int i=0;i<6;i++){v[i]=q%10;q/=10;w[i]=v[i]==9?1:81;W*=w[i];}
 bool edge[8][8]{};for(int x=0;x<8;x++)for(int i=0;i<3;i++){int e=2*i+1-(x>>i&1),j=v[e];bool en=j==9;for(int l=0;l<3;l++)if(l!=i){int s=j%3;j/=3;if(s&&s-1==(x>>l&1))en=true;}if(en)edge[x][x^(1<<i)]=true;}
 int D[8]{};for(int s=0;s<8;s++){int Q[8],h=0,t=1;Q[0]=s;D[s]=1<<s;while(h<t){int x=Q[h++];for(int y=0;y<8;y++)if(!(D[s]>>y&1)&&edge[x][y]){D[s]|=1<<y;Q[t++]=y;}}}
 int reachable=0;for(int u=0;u<8;u++)if(D[0]>>u&1){int C=0;for(int v=0;v<8;v++)if((D[u]>>v&1)&&(D[v]>>u&1))C|=1<<v;bool ok=true;for(int i=0;i<3;i++){int M=0;for(int x=0;x<8;x++)if(x>>i&1)M|=1<<x;if(!(C&M)||!(C&~M))ok=false;}if(ok)reachable|=D[u];}
 for(int g=0;g<8;g++)if(reachable>>g&1)tot[g]+=W;
 }
 for(int g=0;g<8;g++)assert(tot[g]==expect[g]);cout<<"PASS independent explicit all-pairs BFS for all one million local corridor graphs, all eight goal weights\n";
}
