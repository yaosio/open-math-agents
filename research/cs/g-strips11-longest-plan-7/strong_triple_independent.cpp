// Independent direct adjacency and queue BFS on all one million local triples.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){U expected;vector<U> a(100),b(10000);ifstream f("strong-triple-table.txt");f>>expected;for(auto&x:a)f>>x;for(auto&x:b)f>>x;U tot=0,raw=0;vector<U>c(100),d(10000);
 for(int z=0;z<1000000;z++){int q=z,v[6],w[6];for(int i=0;i<6;i++){v[i]=q%10;q/=10;w[i]=v[i]==9?1:81;}
 bool edge[8][8]{};for(int x=0;x<8;x++)for(int i=0;i<3;i++){int e=2*i+1-(x>>i&1),j=v[e];bool y=j==9;for(int l=0;l<3;l++)if(l!=i){int s=j%3;j/=3;if(s&&s-1==(x>>l&1))y=true;}if(y)edge[x][x^(1<<i)]=true;}
 auto reach=[&](bool rev){int Q[8],h=0,t=1;Q[0]=0;bool seen[8]{};seen[0]=true;while(h<t){int x=Q[h++];for(int y=0;y<8;y++)if(!seen[y]&&(rev?edge[y][x]:edge[x][y])){seen[y]=true;Q[t++]=y;}}return t;};
 if(reach(false)!=8||reach(true)!=8)continue;raw++;U r=(U)w[4]*w[5];d[z%10000]+=r;r*=w[2]*w[3];c[z%100]+=r;tot+=r*w[0]*w[1];}
 assert(tot==expected&&a==c&&b==d);cout<<"PASS independent explicit adjacency/queue BFS all 1,000,000 graphs; "<<raw<<" strong; all conditional counts identical\n";
}
