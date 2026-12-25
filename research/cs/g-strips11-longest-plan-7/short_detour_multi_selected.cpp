// All local groups with 1..3 selected helper bits and h=3 total.
// Weights bucketed by zero guard code mask so mandatory used-row
// restrictions can be imposed afterwards, exactly.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using B=__uint128_t;
int main(){unsigned G[6][10]{};for(int e=0;e<6;e++){int i=e/2,s=e&1,ps[2],k=0;for(int j=0;j<3;j++)if(j!=i)ps[k++]=j;
 for(int z=0;z<10;z++)for(int x=0;x<8;x++){if((x>>i&1)==s)continue;bool en=z==9;int w=z;for(int j=0;j<2;j++){int q=w%3;w/=3;if(q&&int(x>>ps[j]&1)==q-1)en=true;}if(en)G[e][z]|=1<<x;}}
 vector<U>F(1000000),R(1000000);for(int z=0;z<1000000;z++){int t=z;unsigned g[6];for(int i=0;i<6;i++){g[i]=G[i][t%10];t/=10;}auto distances=[&](bool rev){unsigned f=1,seen=1;int l=0,d[8];fill(d,d+8,15);while(f){for(int u=0;u<8;u++)if(f>>u&1)d[u]=l;unsigned q=0;for(int i=0;i<3;i++){int sh=1<<i;if(!rev)q|=((f&g[2*i])>>sh)|((f&g[2*i+1])<<sh);else q|=((f<<sh)&g[2*i])|((f>>sh)&g[2*i+1]);}f=q&~seen;seen|=f;l++;}U v=0;for(int i=0;i<8;i++)v|=U(d[i])<<(6*i);return v;};F[z]=distances(false);R[z]=distances(true);}
 int a[28],b[28],w[28];for(int z=0;z<27;z++){int d=z/9,x=z%9;a[z]=d==1?9:x;b[z]=d==2?9:x;w[z]=z?8:1;}a[27]=b[27]=9;w[27]=514;
 struct Term{int x,y;unsigned mask;U w;};vector<Term>V;for(int i=0;i<28;i++)for(int j=0;j<28;j++)for(int k=0;k<28;k++)for(int l=0;l<28;l++)V.push_back({100*a[i]+1000*a[j]+10000*a[k]+100000*a[l],100*b[i]+1000*b[j]+10000*b[k]+100000*b[l],unsigned((!i)*4+(!j)*8+(!k)*16+(!l)*32),U(w[i])*w[j]*w[k]*w[l]});
 U ONE=0,HS[3]{};for(int i=0;i<8;i++){ONE|=U(1)<<(6*i);for(int r=1;r<=3;r++)if(i&((1<<r)-1))HS[r-1]|=U(32)<<(6*i);}U H=32*ONE,cnt[2][3][64]{};
 auto t0=chrono::steady_clock::now();
 for(int j0=0;j0<28;j0++)for(int j1=0;j1<28;j1++){int x=a[j0]+10*a[j1],y=b[j0]+10*b[j1];unsigned m=(!j0)+2*(!j1);U wt=U(w[j0])*w[j1];
 for(auto&v:V){U z=F[x+v.x]+R[y+v.y],q0=((z|H)-9*ONE)&H,q1=((z|H)-15*ONE)&H;for(int r=0;r<3;r++){if((q0&HS[r])==HS[r])cnt[0][r][m|v.mask]+=wt*v.w;if((q1&HS[r])==HS[r])cnt[1][r][m|v.mask]+=wt*v.w;}}}
 for(int q=0;q<2;q++)for(int r=0;r<3;r++)for(int req=0;req<64;req++){U s=0;for(int m=0;m<64;m++){U w=1;for(int j=0;j<6;j++)if(m>>j&1)w*=req>>j&1?7:8;s+=cnt[q][r][m]*w;}cout<<q<<" "<<r+1<<" "<<req<<" "<<s<<endl;}
 cerr<<"seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
