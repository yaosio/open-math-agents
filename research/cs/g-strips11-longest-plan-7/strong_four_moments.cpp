// Conditional exact counts for one specified outside variable making both
// triple slices strong. Each of six local row codes has 28 possibilities.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){unsigned G[6][10]{};for(int e=0;e<6;e++){int i=e/2,s=e&1,ps[2],k=0;for(int j=0;j<3;j++)if(j!=i)ps[k++]=j;
 for(int z=0;z<10;z++)for(int x=0;x<8;x++){if((x>>i&1)==s)continue;bool en=z==9;int w=z;for(int j=0;j<2;j++){int q=w%3;w/=3;if(q&&int(x>>ps[j]&1)==q-1)en=true;}if(en)G[e][z]|=1<<x;}}
 vector<uint8_t>strong(1000000);for(int z=0;z<1000000;z++){int t=z;unsigned g[6];for(int i=0;i<6;i++){g[i]=G[i][t%10];t/=10;}auto close=[&](bool rev){unsigned fr=1,seen=1;while(fr){unsigned q=0;for(int i=0;i<3;i++){int sh=1<<i;if(!rev)q|=((fr&g[2*i])>>sh)|((fr&g[2*i+1])<<sh);else q|=((fr<<sh)&g[2*i])|((fr>>sh)&g[2*i+1]);}fr=q&~seen;seen|=fr;}return seen;};strong[z]=close(false)==255&&close(true)==255;}
 struct M{U n=0,s=0,q=0;};auto mult=[](M a,M b)->M{return {a.n*b.n,a.s*b.n+a.n*b.s,a.q*b.n+2*a.s*b.s+a.n*b.q};};
 auto accum=[](M&a,M b){a.n+=b.n;a.s+=b.s;a.q+=b.q;};
 int a[28],b[28];M w[28];for(int z=0;z<27;z++){int d=z/9,x=z%9,r=(x%3!=0)+(x/3!=0)+(d!=0);a[z]=d==1?9:x;b[z]=d==2?9:x;w[z]={27,U(27*r+54),U(27*r*r+108*r+126)};}a[27]=b[27]=9;w[27]={1,7,49};
 int last0[784],last1[784];M wt[784];for(int x=0;x<28;x++)for(int y=0;y<28;y++){int z=x+28*y;last0[z]=10000*a[x]+100000*a[y];last1[z]=10000*b[x]+100000*b[y];wt[z]=mult(w[x],w[y]);}
 vector<M>c1(784),c2(28*28*28*28);U tot=0;auto t0=chrono::steady_clock::now();
 for(int i=0;i<28;i++)for(int j=0;j<28;j++)for(int k=0;k<28;k++)for(int l=0;l<28;l++){int z=i+28*j+784*k+21952*l;int x=a[i]+10*a[j]+100*a[k]+1000*a[l],y=b[i]+10*b[j]+100*b[k]+1000*b[l];M c{};for(int t=0;t<784;t++)if(strong[x+last0[t]]&&strong[y+last1[t]])accum(c,wt[t]);c2[z]=c;accum(c1[z%784],mult(mult(c,w[k]),w[l]));tot+=c.n*w[i].n*w[j].n*w[k].n*w[l].n;}
 assert(tot==40334770300194415ULL);ofstream f("strong-four-moments.bin",ios::binary);f.write((char*)c1.data(),c1.size()*sizeof(M));f.write((char*)c2.data(),c2.size()*sizeof(M));cout<<"exact private-row moment tables count "<<tot<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
