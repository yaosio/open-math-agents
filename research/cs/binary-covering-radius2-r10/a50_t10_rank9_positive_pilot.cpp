#include<bits/stdc++.h>
using namespace std;
struct RNG{uint64_t s=0x9e3779b97f4a7c15;uint64_t next(){s^=s<<7;s^=s>>9;return s;}int i(int n){return next()%n;}double u(){return (next()>>11)*0x1p-53;}};
int main(int argc,char**argv){int epochs=atoi(argv[1]),steps=atoi(argv[2]);RNG r;int A[50],C[1024],used[512];int best=1023;int B[50];double temp0=2.6;for(int i=0;i<10;i++){int q=i?1<<(i-1):0;A[2*i]=q;A[2*i+1]=q^512;}
for(int e=0;e<epochs;e++){fill(C,C+1024,0);fill(used,used+512,0);for(int i=0;i<20;i++)used[A[i]&511]=1;
if(e&&e%4){for(int i=20;i<50;i++){A[i]=B[i];used[A[i]&511]=1;}for(int j=0;j<4;j++){int i=20+r.i(30),q;do q=r.i(512);while(used[q]);used[A[i]&511]=0;A[i]=q|(r.i(2)<<9);used[q]=1;}}
else for(int i=20;i<50;i++){int q;do q=r.i(512);while(used[q]);used[q]=1;A[i]=q|(r.i(2)<<9);}
int holes=1023;for(int i=0;i<50;i++)for(int j=0;j<i;j++)if(C[A[i]^A[j]]++==0)holes--;int cost=holes;
for(int it=0;it<steps;it++){int i=20+r.i(30),old=A[i],nw;if(r.i(6)==0)nw=old^512;else{int q;do q=r.i(512);while(used[q]);nw=q|(r.i(2)<<9);}
int h=holes;for(int j=0;j<50;j++)if(j!=i){if(--C[old^A[j]]==0)h++;if(C[nw^A[j]]++==0)h--;}
double temp=temp0*exp(-3.5*it/double(steps));if(h<=holes||r.u()<exp((holes-h)/temp)){used[old&511]=0;used[nw&511]=1;A[i]=nw;holes=h; if(holes<best){best=holes;copy(A,A+50,B);cout<<"best "<<best<<" epoch "<<e<<" iter "<<it<<endl;ofstream f("a50-t10-rank9-positive-best.json");f<<"[";for(int j=0;j<50;j++)f<<(j?",":"")<<B[j];f<<"]\n";if(!best)return 0;}}
else for(int j=0;j<50;j++)if(j!=i){C[nw^A[j]]--;C[old^A[j]]++;}
}
if(e%20==0)cerr<<"epoch "<<e<<" best "<<best<<endl;
}}
