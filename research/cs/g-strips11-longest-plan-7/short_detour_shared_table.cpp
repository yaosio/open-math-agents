// Exact conditional failure of a 9- or 15-move repair using selected helper j
// and two unselected auxiliary bits. Target i is monotone once.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){unsigned G[6][10]{};for(int e=0;e<6;e++){int i=e/2,s=e&1,ps[2],k=0;for(int j=0;j<3;j++)if(j!=i)ps[k++]=j;
 for(int z=0;z<10;z++)for(int x=0;x<8;x++){if((x>>i&1)==s)continue;bool en=z==9;int w=z;for(int j=0;j<2;j++){int q=w%3;w/=3;if(q&&int(x>>ps[j]&1)==q-1)en=true;}if(en)G[e][z]|=1<<x;}}
 vector<unsigned>F(1000000),R(1000000);for(int z=0;z<1000000;z++){int t=z;unsigned g[6];for(int i=0;i<6;i++){g[i]=G[i][t%10];t/=10;}auto distances=[&](bool rev){unsigned f=1,seen=1;int l=0,d[8];fill(d,d+8,15);while(f){for(int u=0;u<8;u++)if(f>>u&1)d[u]=l;unsigned q=0;for(int i=0;i<3;i++){int sh=1<<i;if(!rev)q|=((f&g[2*i])>>sh)|((f&g[2*i+1])<<sh);else q|=((f<<sh)&g[2*i])|((f>>sh)&g[2*i+1]);}f=q&~seen;seen|=f;l++;}unsigned v=0;for(int i=0;i<4;i++)v|=unsigned(d[2*i+1])<<(6*i);return v;};F[z]=distances(false);R[z]=distances(true);}
 int a[28],b[28],w[28];for(int z=0;z<27;z++){int d=z/9,x=z%9;a[z]=d==1?9:x;b[z]=d==2?9:x;w[z]=8;}a[27]=b[27]=9;w[27]=514;
 constexpr unsigned ONE=1+(1<<6)+(1<<12)+(1<<18),H=32*ONE;
 ofstream o("short-detour-shared-table.bin",ios::binary);auto t0=chrono::steady_clock::now();
 U v[2];for(int j0=0;j0<28;j0++)for(int j1=0;j1<28;j1++)for(int k0=0;k0<28;k0++)for(int k1=0;k1<28;k1++){
 int x=a[j0]+10*a[j1]+100*a[k0]+1000*a[k1],y=b[j0]+10*b[j1]+100*b[k0]+1000*b[k1];v[0]=v[1]=0;
 for(int l0=0;l0<28;l0++)for(int l1=0;l1<28;l1++){unsigned z=F[x+10000*a[l0]+100000*a[l1]]+R[y+10000*b[l0]+100000*b[l1]];U wt=U(w[l0])*w[l1];if((((z|H)-9*ONE)&H)==H)v[0]+=wt;if((((z|H)-15*ONE)&H)==H)v[1]+=wt;}
 o.write((char*)v,sizeof(v));}
 cout<<"shared four conditioned rows 28^6 counts seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
