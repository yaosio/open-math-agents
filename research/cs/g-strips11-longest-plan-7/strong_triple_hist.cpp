// Histograms of strong local triples by number of unconditional/nonempty guards.
// Each histogram stores counts, not weighted probabilities.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){unsigned G[6][10]{};int r[10]{},un[10]{};for(int z=0;z<9;z++)r[z]=(z%3!=0)+(z/3!=0);un[9]=1;
 for(int e=0;e<6;e++){int i=e/2,s=e&1,ps[2],k=0;for(int j=0;j<3;j++)if(j!=i)ps[k++]=j;
 for(int z=0;z<10;z++)for(int x=0;x<8;x++){if((x>>i&1)==s)continue;bool en=z==9;int w=z;for(int j=0;j<2;j++){int q=w%3;w/=3;if(q&&int(x>>ps[j]&1)==q-1)en=true;}if(en)G[e][z]|=1<<x;}}
 static U h[7][13],c1[100][5][9],c2[10000][3][5];
 for(int z=0;z<1000000;z++){int t=z,a[6];unsigned g[6];for(int i=0;i<6;i++){a[i]=t%10;t/=10;g[i]=G[i][a[i]];}
 auto close=[&](bool rev){unsigned fr=1,seen=1;while(fr){unsigned q=0;for(int i=0;i<3;i++){int sh=1<<i;if(!rev)q|=((fr&g[2*i])>>sh)|((fr&g[2*i+1])<<sh);else q|=((fr<<sh)&g[2*i])|((fr>>sh)&g[2*i+1]);}fr=q&~seen;seen|=fr;}return seen;};
 if(close(false)!=255||close(true)!=255)continue;int n2=un[a[4]]+un[a[5]],r2=r[a[4]]+r[a[5]];
 c2[z%10000][n2][r2]++;n2+=un[a[2]]+un[a[3]];r2+=r[a[2]]+r[a[3]];c1[z%100][n2][r2]++;n2+=un[a[0]]+un[a[1]];r2+=r[a[0]]+r[a[1]];h[n2][r2]++;
 }
 // Joint histogram dimensions: unconditional count, selected literals,
 // number of unspecified core-external variable guard slots.
 struct Joint{int a,b,u,r,f;};vector<Joint> j1,j2;
 for(int a=0;a<9;a++)for(int b=0;b<9;b++){j1.push_back({a,b,0,r[a]+r[b],2});if(a%3==b%3)j2.push_back({a,b,0,r[a]+r[b]-(a%3!=0),3});}
 j1.push_back({9,9,1,0,0});j2.push_back({9,9,1,0,0});
 struct H{int u,r;U z;};vector<H> V1[100],V2[10000];
 for(int i=0;i<100;i++)for(int u=0;u<5;u++)for(int r=0;r<9;r++)if(c1[i][u][r])V1[i].push_back({u,r,c1[i][u][r]});
 for(int i=0;i<10000;i++)for(int u=0;u<3;u++)for(int r=0;r<5;r++)if(c2[i][u][r])V2[i].push_back({u,r,c2[i][u][r]});
 static U p1[11][61][61],p2[9][49][49];
 for(auto a:j1)for(auto b:j1)for(auto x:V1[a.a+10*b.a])for(auto y:V1[a.b+10*b.b]){int u=a.u+b.u+x.u+y.u,rr=a.r+b.r+x.r+y.r,f=a.f+b.f+4*(8-x.u-y.u);p1[u][rr][f]+=x.z*y.z;}
 for(auto a:j2)for(auto b:j2)for(auto c:j2)for(auto d:j2)for(auto x:V2[a.a+10*b.a+100*c.a+1000*d.a])for(auto y:V2[a.b+10*b.b+100*c.b+1000*d.b]){int u=a.u+b.u+c.u+d.u+x.u+y.u,rr=a.r+b.r+c.r+d.r+x.r+y.r,f=a.f+b.f+c.f+d.f+4*(4-x.u-y.u);p2[u][rr][f]+=x.z*y.z;}
 ofstream o("strong-triple-hist.txt");for(int u=0;u<7;u++)for(int r=0;r<13;r++)if(h[u][r])o<<"0 "<<u<<" "<<r<<" "<<4*(6-u)<<" "<<h[u][r]<<"\n";
 for(int u=0;u<11;u++)for(int r=0;r<61;r++)for(int f=0;f<61;f++)if(p1[u][r][f])o<<"1 "<<u<<" "<<r<<" "<<f<<" "<<p1[u][r][f]<<"\n";
 for(int u=0;u<9;u++)for(int r=0;r<49;r++)for(int f=0;f<49;f++)if(p2[u][r][f])o<<"2 "<<u<<" "<<r<<" "<<f<<" "<<p2[u][r][f]<<"\n";
 cout<<"histograms saved\n";
}
