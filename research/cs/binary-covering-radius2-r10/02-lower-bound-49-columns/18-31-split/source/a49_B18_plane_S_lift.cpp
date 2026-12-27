#include<bits/stdc++.h>
using namespace std;
int S[14],B[18]={0,1,2,3},fidx[7];long long total,pairpass,planepass,spectrumpass,flatpass;
int project(int x,int a,int b){
 int i=__builtin_ctz((unsigned)a);if((x>>i)&1)x^=a;if((b>>i)&1)b^=a;
 int j=__builtin_ctz((unsigned)b);if((x>>j)&1)x^=b;
 return x; // zeroed pivots; retains 9-bit word, equivalent quotient.
}
bool checkPlane(int i,int j,int k,int l){
 int a=B[i]^B[j],b=B[i]^B[k];int q[14],n=0;
 for(int p=0;p<18;p++)if(p!=i&&p!=j&&p!=k&&p!=l)q[n++]=project(B[p]^B[i],a,b);
 int cnt[512]={},mx=0,twos=0;
 for(int p=0;p<14;p++)for(int r=0;r<p;r++){int z=++cnt[q[p]^q[r]];mx=max(mx,z);}
 for(int z:cnt){if(z>2&&z!=5&&z!=7)return false;if(z==2)twos++;}
 // A necessary histogram from all 93 compatible S prototypes.
 int big=0;for(int z:cnt)if(z>2)big++;
 if(big!=1)return false;
 if(mx!=5&&mx!=7)return false;
 return true;
}
void check(){
 total++;
 int pairs[512]={},ai[512],aj[512];int used=0;set<int> planes;
 for(int i=0;i<18;i++)for(int j=0;j<i;j++){
  int d=B[i]^B[j];int m=++pairs[d];
  if(m>2)return;
  if(m==1)ai[d]=i,aj[d]=j;
  else {
   int p=(1<<i)|(1<<j)|(1<<ai[d])|(1<<aj[d]);
   if(planes.insert(p).second){if(used&p)return;used|=p;}
  }
 }
 pairpass++;
 for(int p:planes){
  int I[4],n=0;for(int i=0;i<18;i++)if(p>>i&1)I[n++]=i;
  assert(n==4);
  if(!checkPlane(I[0],I[1],I[2],I[3]))return;
 }
 planepass++;
 int W[512]={};for(int x:B)W[x]=1;
 for(int h=1;h<512;h*=2)for(int j=0;j<512;j+=2*h)for(int k=0;k<h;k++){int a=W[j+k],b=W[j+k+h];W[j+k]=a+b;W[j+k+h]=a-b;}
 for(int i=1;i<512;i++)if(abs(W[i])>12)return;
 spectrumpass++;
 cout<<"KEEP ";for(int x:B)cout<<x<<",";cout<<"\n";
}
void rec(int d){if(d==7){check();return;}int i=fidx[d];for(int v=0;v<4;v++){B[i+4]=(S[i]<<2)|v;rec(d+1);}}
int main(){int id;while(cin>>id){
 for(int&x:S)cin>>x;
 bool span[128]={};span[0]=true;int k=0,free=0;
 for(int i=0;i<14;i++){
  B[i+4]=S[i]<<2;
  if(!span[S[i]]){bool t[128];copy(span,span+128,t);for(int x=0;x<128;x++)if(t[x])span[x^S[i]]=true;k++;}
  else fidx[free++]=i;
 }
 assert(k==7&&free==7);total=pairpass=planepass=spectrumpass=0;rec(0);
 cerr<<id<<" total "<<total<<" pair "<<pairpass<<" plane "<<planepass<<" spectrum "<<spectrumpass<<"\n";
}}
