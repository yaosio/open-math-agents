// Exact conditional failure of a 9- or 15-move repair using selected helper j
// and two unselected auxiliary bits. Target i is monotone once.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){unsigned G[6][10]{};for(int e=0;e<6;e++){int i=e/2,s=e&1,ps[2],k=0;for(int j=0;j<3;j++)if(j!=i)ps[k++]=j;
 for(int z=0;z<10;z++)for(int x=0;x<8;x++){if((x>>i&1)==s)continue;bool en=z==9;int w=z;for(int j=0;j<2;j++){int q=w%3;w/=3;if(q&&int(x>>ps[j]&1)==q-1)en=true;}if(en)G[e][z]|=1<<x;}}
 vector<unsigned>F(1000000),R(1000000);for(int z=0;z<1000000;z++){int t=z;unsigned g[6];for(int i=0;i<6;i++){g[i]=G[i][t%10];t/=10;}auto distances=[&](bool rev){unsigned f=1,seen=1;int l=0,d[8];fill(d,d+8,15);while(f){for(int u=0;u<8;u++)if(f>>u&1)d[u]=l;unsigned q=0;for(int i=0;i<3;i++){int sh=1<<i;if(!rev)q|=((f&g[2*i])>>sh)|((f&g[2*i+1])<<sh);else q|=((f<<sh)&g[2*i])|((f>>sh)&g[2*i+1]);}f=q&~seen;seen|=f;l++;}unsigned v=0;for(int i=0;i<4;i++)v|=unsigned(d[2*i+1])<<(6*i);return v;};F[z]=distances(false);R[z]=distances(true);}
 int a[28],b[28],w[28];for(int z=0;z<27;z++){int d=z/9,x=z%9;a[z]=d==1?9:x;b[z]=d==2?9:x;w[z]=8;}a[27]=b[27]=9;w[27]=514;
 struct Term{int x,y,w;};vector<Term>V;for(int i=0;i<28;i++)for(int j=0;j<28;j++)for(int k=0;k<28;k++)for(int l=0;l<28;l++)V.push_back({100*a[i]+1000*a[j]+10000*a[k]+100000*a[l],100*b[i]+1000*b[j]+10000*b[k]+100000*b[l],w[i]*w[j] /* fill below avoiding int overflow */});
 // compute weights in uint64 (514^4 exceeds int range)
 vector<U>W;W.reserve(V.size());for(int i=0;i<28;i++)for(int j=0;j<28;j++)for(int k=0;k<28;k++)for(int l=0;l<28;l++)W.push_back(U(w[i])*w[j]*w[k]*w[l]);
 constexpr unsigned ONE=1+(1<<6)+(1<<12)+(1<<18),H=32*ONE;
 ofstream o("short-detour-twoaux-table.txt");auto t0=chrono::steady_clock::now();
 for(int j0=0;j0<28;j0++)for(int j1=0;j1<28;j1++){int x=a[j0]+10*a[j1],y=b[j0]+10*b[j1];U q9=0,q15=0;for(size_t k=0;k<V.size();k++){unsigned z=F[x+V[k].x]+R[y+V[k].y];if((((z|H)-9*ONE)&H)==H)q9+=W[k];if((((z|H)-15*ONE)&H)==H)q15+=W[k];}o<<q9<<" "<<q15<<"\n";}
 cout<<"twoaux 28^6 local helper assignments counted; seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
