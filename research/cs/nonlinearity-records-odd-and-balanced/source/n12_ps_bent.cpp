#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <random>
#include <vector>
#include <chrono>
using namespace std;
constexpr int N=4096;
int mul(int a,int b){int z=0;while(b){if(b&1)z^=a;b>>=1;a<<=1;if(a&64)a^=67;}return z;}
int trace(int a){int z=0;for(int i=0;i<6;i++){z^=a;a=mul(a,a);}assert(z<2);return z;}
int inv[64],PL[N],DL[N],W[N],s[65],plusE[65],minusE[65];int8_t H[N][N];bool neg[65],used[N];vector<int>D;
void update(int z,int k){if(z)s[PL[z]]+=k;for(int w=0;w<N;w++)W[w]+=k*H[z][w];}
int evaluate(){fill(plusE,plusE+65,0);fill(minusE,minusE+65,0);for(int w=1;w<N;w++){int x=W[w],l=DL[w];if(x>4)minusE[l]+=(x-4)*(x-4);else if(x<-4)plusE[l]+=(x+4)*(x+4);}int E=0;vector<pair<int,int>> c;for(int i=0;i<65;i++){E+=plusE[i];neg[i]=false;if(!s[i])c.push_back({minusE[i]-plusE[i],i});}assert(c.size()>=32);nth_element(c.begin(),c.begin()+32,c.end());for(int j=0;j<32;j++){E+=c[j].first;neg[c[j].second]=true;}return E;}
void report(int score,int rep,int iter){int bad=0,maxw=0;for(int w=0;w<N;w++){int b=w&&neg[DL[w]]?-64:64;int a=abs(b-2*W[w]);bad+=a>72;maxw=max(maxw,a);}printf("best %d bad %d max %d rep %d iter %d\n",score,bad,maxw,rep,iter);fflush(stdout);FILE*f=fopen("results/n12_ps_best.txt","w");for(int d:D)fprintf(f,"%d ",d);fputs("\n",f);for(int i=0;i<65;i++)if(neg[i])fprintf(f,"%d ",i);fputs("\n",f);fclose(f);}
int main(int argc,char**argv){int steps=argc>1?atoi(argv[1]):100000;for(int a=1;a<64;a++){for(int b=1;b<64;b++)if(mul(a,b)==1)inv[a]=b;assert(inv[a]);}int T[64][64];for(int a=0;a<64;a++)for(int b=0;b<64;b++)T[a][b]=trace(mul(a,b));for(int z=0;z<N;z++){int x=z%64,y=z/64;PL[z]=x?mul(y,inv[x]):64;DL[z]=y?mul(x,inv[y]):64;for(int w=0;w<N;w++)H[z][w]=(T[x][w%64]^T[y][w/64])?-1:1;}int seed[]={3,4,6,7,9,10,16,18,23,25,27,29,30,31,32,34,35,36,37,38,39,42,43,44,47,48,50,51,52,53,56,57};mt19937 r(6527);int global=100000000;for(int rep=0;rep<30;rep++){for(int z:D){used[z]=false;update(z,-1);}D.clear();for(int i=0;i<32;i++){int z;if(rep%3==0)z=seed[i];else if(rep%3==1)z=seed[i]+64*mul(seed[i],r()%8);else z=seed[i]+64*(r()%64);used[z]=true;D.push_back(z);update(z,1);}int E=evaluate();if(E<global){global=E;report(E,rep,0);}for(int t=0;t<steps;t++){int i=r()%32,a=D[i],b;do{if(r()%4==0){int l=PL[a],x=r()%64;b=l==64?64*x:x+64*mul(x,l);}else b=r()%N;}while(used[b]);update(a,-1);update(b,1);int e=evaluate();double temp=.5+40.*(1.-double(t)/steps);if(e<=E||r()%1000000<1000000.*exp((E-e)/temp)){used[a]=false;used[b]=true;D[i]=b;E=e;if(E<global){global=E;report(E,rep,t);if(!E)return 0;}}else{update(b,-1);update(a,1);}}}}
