// Count a sufficient 4-core strong event: both 3-bit pivot slices strong,
// and each pivot direction has some guard inside the triple (or unconditional).
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){unsigned G[6][10]{};for(int e=0;e<6;e++){int i=e/2,s=e&1,ps[2],k=0;for(int j=0;j<3;j++)if(j!=i)ps[k++]=j;
 for(int z=0;z<10;z++)for(int x=0;x<8;x++){if((x>>i&1)==s)continue;bool en=z==9;int w=z;for(int j=0;j<2;j++){int q=w%3;w/=3;if(q&&int(x>>ps[j]&1)==q-1)en=true;}if(en)G[e][z]|=1<<x;}}
 vector<uint8_t>strong(1000000),corr(1000000);int raw=0;for(int z=0;z<1000000;z++){int t=z;unsigned g[6];for(int i=0;i<6;i++){g[i]=G[i][t%10];t/=10;}auto close=[&](bool rev){unsigned fr=1,seen=1;while(fr){unsigned q=0;for(int i=0;i<3;i++){int sh=1<<i;if(!rev)q|=((fr&g[2*i])>>sh)|((fr&g[2*i+1])<<sh);else q|=((fr<<sh)&g[2*i])|((fr>>sh)&g[2*i+1]);}fr=q&~seen;seen|=fr;}return seen;};strong[z]=close(false)==255&&close(true)==255;raw+=strong[z];
 auto reach=[&](int s,bool rev){unsigned f=1<<s,seen=f;while(f){unsigned q=0;for(int i=0;i<3;i++){int sh=1<<i;if(!rev)q|=((f&g[2*i])>>sh)|((f&g[2*i+1])<<sh);else q|=((f<<sh)&g[2*i])|((f>>sh)&g[2*i+1]);}f=q&~seen;seen|=f;}return seen;};
 unsigned q=reach(0,false),good=0;while(q){int u=__builtin_ctz(q);unsigned F=reach(u,false),C=F&reach(u,true);q&=~C;bool ok=true;for(unsigned mask:{0xaaU,0xccU,0xf0U})if(!(C&mask)||!(C&~mask))ok=false;if(ok)good|=F;}corr[z]=good;}
 U count=0,total=0,h[7]{},paircount=0,anycount=0;
 using W=__uint128_t;struct M{W n=0,s=0,q=0;};M single{},pair{},cross[8]{};W P[25];P[0]=1;for(int i=1;i<25;i++)P[i]=3*P[i-1];
 auto addmom=[&](M&x,U num,int d,int f){W w=P[f],s=f?2*f*P[f-1]:0,q=s+(f>=2?W(4)*f*(f-1)*P[f-2]:0);x.n+=num*w;x.s+=num*(s+d*w);x.q+=num*(q+2*d*s+d*d*w);};
 auto str=[](W x){string s;do{s+=char('0'+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;};int pw[6]={1,10,100,1000,10000,100000};auto start=chrono::steady_clock::now();
 for(int z=0;z<1000000;z++){int t=z,m=0,delta[6],add[64]{},cnt[64]{};U w=1;for(int i=0;i<6;i++){int a=t%10;t/=10;delta[i]=(9-a)*pw[i];if(a!=9){m|=1<<i;w*=27;}}
 for(int s=0;s<64;s++){if(s)add[s]=add[s&(s-1)]+delta[__builtin_ctz((unsigned)s)];if((s&m)==s)cnt[s]=strong[z+add[s]];}
 for(int i=0;i<6;i++)if(m>>i&1)for(int s=0;s<64;s++)if(s>>i&1)cnt[s]+=cnt[s^(1<<i)];
 int c=0;for(int s=m;;s=(s-1)&m){if(strong[z+add[s]])c+=cnt[m^s];if(!s)break;}
 int nh[7]{},rbase=0,uncond=0,tz=z;for(int i=0;i<6;i++){int q=tz%10;tz/=10;if(q==9)uncond++;else rbase+=(q%3!=0)+(q/3!=0);}for(int a=m;;a=(a-1)&m){if(strong[z+add[a]]){int r=m^a;for(int b=r;;b=(b-1)&r){if(strong[z+add[b]])nh[__builtin_popcount((unsigned)(a|b))]++;if(!b)break;}}if(!a)break;}
 int sumh=0,k=__builtin_popcount((unsigned)m);for(int d=0;d<7;d++){sumh+=nh[d];if(nh[d]){addmom(single,nh[d],7*uncond+rbase+d,3*k);for(int g=0;g<8;g++)if(corr[z]>>g&1)addmom(cross[g],nh[d],7*uncond+rbase+d,3*k);for(int e=0;e<7;e++)if(nh[e])addmom(pair,U(nh[d])*nh[e],7*uncond+rbase+d+e,2*k);}}assert(sumh==c);count+=w*c;U nk=1;for(int i=0;i<__builtin_popcount((unsigned)m);i++)nk*=3;paircount+=(U)c*c*nk*nk;U bad=nk-c;anycount+=nk*nk*nk*nk-bad*bad*bad*bad;h[__builtin_popcount((unsigned)m)]+=w*c;U n=1;for(int i=0;i<__builtin_popcount((unsigned)m);i++)n*=3;total+=w*n;
 }
 cout<<"local strong triple "<<raw<<" both strong slice weighted count "<<count<<" total "<<total<<" probability "<<setprecision(12)<<double(count)/total<<" pivot existence factor "<<pow(703.0/730,2)<<" strong4 sufficient probability "<<double(count)/total*pow(703.0/730,2)<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";cout<<"two different outsider intersection count "<<paircount<<" any four outsiders union count "<<anycount<<"\n";cout<<"single moments "<<str(single.n)<<" "<<str(single.s)<<" "<<str(single.q)<<"\n";cout<<"same triple different outsider moments "<<str(pair.n)<<" "<<str(pair.s)<<" "<<str(pair.q)<<"\n";for(int g=0;g<8;g++)cout<<"cross corridor "<<g<<" "<<str(cross[g].n)<<" "<<str(cross[g].s)<<" "<<str(cross[g].q)<<"\n";for(int i=0;i<7;i++)cout<<i<<" "<<h[i]<<"\n";
}
