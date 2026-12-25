// Count a sufficient 4-core strong event: both 3-bit pivot slices strong,
// and each pivot direction has some guard inside the triple (or unconditional).
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){unsigned G[6][10]{};for(int e=0;e<6;e++){int i=e/2,s=e&1,ps[2],k=0;for(int j=0;j<3;j++)if(j!=i)ps[k++]=j;
 for(int z=0;z<10;z++)for(int x=0;x<8;x++){if((x>>i&1)==s)continue;bool en=z==9;int w=z;for(int j=0;j<2;j++){int q=w%3;w/=3;if(q&&int(x>>ps[j]&1)==q-1)en=true;}if(en)G[e][z]|=1<<x;}}
 vector<uint8_t>strong(1000000),corr(1000000);int raw=0;for(int z=0;z<1000000;z++){int t=z;unsigned g[6];for(int i=0;i<6;i++){g[i]=G[i][t%10];t/=10;}auto close=[&](bool rev){unsigned fr=1,seen=1;while(fr){unsigned q=0;for(int i=0;i<3;i++){int sh=1<<i;if(!rev)q|=((fr&g[2*i])>>sh)|((fr&g[2*i+1])<<sh);else q|=((fr<<sh)&g[2*i])|((fr>>sh)&g[2*i+1]);}fr=q&~seen;seen|=fr;}return seen;};strong[z]=close(false)==255&&close(true)==255;raw+=strong[z];
 auto reach=[&](int s,bool rev){unsigned f=1<<s,seen=f;while(f){unsigned q=0;for(int i=0;i<3;i++){int sh=1<<i;if(!rev)q|=((f&g[2*i])>>sh)|((f&g[2*i+1])<<sh);else q|=((f<<sh)&g[2*i])|((f>>sh)&g[2*i+1]);}f=q&~seen;seen|=f;}return seen;};
 unsigned q=reach(0,false),good=0;while(q){int u=__builtin_ctz(q);unsigned F=reach(u,false),C=F&reach(u,true);q&=~C;bool ok=true;for(unsigned mask:{0xaaU,0xccU,0xf0U})if(!(C&mask)||!(C&~mask))ok=false;if(ok)good|=F;}corr[z]=good;}
 // Independently enumerate 28^6 local rows; code z maps to two
 // strong checks and a base corridor check.
 using W=__uint128_t;struct M{W n=0,s=0,q=0;};M cross[8]{};
 int a[28],b[28],base[28],r[28],u[28];for(int z=0;z<27;z++){int d=z/9,x=z%9;a[z]=d==1?9:x;b[z]=d==2?9:x;base[z]=x;r[z]=(x%3!=0)+(x/3!=0)+(d!=0);u[z]=0;}a[27]=b[27]=base[27]=9;r[27]=0;u[27]=1;
 W P[19];P[0]=1;for(int i=1;i<19;i++)P[i]=3*P[i-1];
 struct Last{int a,b,c,d,u;};Last last[784];for(int i=0;i<28;i++)for(int j=0;j<28;j++)last[i+28*j]={10000*a[i]+100000*a[j],10000*b[i]+100000*b[j],10000*base[i]+100000*base[j],r[i]+r[j],u[i]+u[j]};
 for(int i=0;i<28;i++)for(int j=0;j<28;j++)for(int k=0;k<28;k++)for(int l=0;l<28;l++){int x=a[i]+10*a[j]+100*a[k]+1000*a[l],y=b[i]+10*b[j]+100*b[k]+1000*b[l],z=base[i]+10*base[j]+100*base[k]+1000*base[l],d=r[i]+r[j]+r[k]+r[l],v=u[i]+u[j]+u[k]+u[l];
  for(auto t:last)if(strong[x+t.a]&&strong[y+t.b]&&corr[z+t.c]){int f=3*(6-v-t.u),r0=d+t.d+7*(v+t.u);W N=P[f],S=f?2*f*P[f-1]:0,Q=S+(f>=2?W(4)*f*(f-1)*P[f-2]:0);for(int g=0;g<8;g++)if(corr[z+t.c]>>g&1){cross[g].n+=N;cross[g].s+=S+r0*N;cross[g].q+=Q+2*r0*S+r0*r0*N;}}}
 auto str=[](W x){string s;do{s+=char('0'+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;};
 for(int g=0;g<8;g++)cout<<"cross corridor "<<g<<" "<<str(cross[g].n)<<" "<<str(cross[g].s)<<" "<<str(cross[g].q)<<"\n";
}
