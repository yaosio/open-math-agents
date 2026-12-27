#include<bits/stdc++.h>
using namespace std;
int n[128],u[128],v[128],W[128],signs[128][128],orig[128],bestn[128],C, F; 
int cost(int q){return n[q]==2?0:max(0,(n[q]==1?4:8)-(n[q]==1?u[q]+v[q]:2*u[q]+v[q]));}
int fw(int q){return max(0,abs(W[q])-16)/2;}
void mod(int a,int delta){int old=n[a],now=old+delta;assert(0<=now&&now<=2);
 C-=cost(a);n[a]=now;C+=cost(a);
 for(int b=1;b<128;b++)if(b!=a&&n[b]){int q=a^b;C-=cost(q);
 if(old){if(old==1&&n[b]==1)v[q]--;else u[q]--;}
 if(now){if(now==1&&n[b]==1)v[q]++;else u[q]++;}C+=cost(q);}
 for(int q=1;q<128;q++){F-=fw(q);W[q]+=delta*signs[q][a];F+=fw(q);}
}
void reset(int *p){fill(n,n+128,0);fill(u,u+128,0);fill(v,v+128,0);fill(W,W+128,4);n[0]=4;C=127*8;F=0;for(int a=1;a<128;a++)for(int j=0;j<p[a];j++)mod(a,1);}
void print(){int t=count(n+1,n+128,2);cout<<t;for(int i=1;i<128;i++)if(n[i]==2)cout<<" "<<i;for(int i=1;i<128;i++)if(n[i]==1)cout<<" "<<i;cout<<endl;}
int main(int argc,char**argv){int seed=atoi(argv[1]),rounds=atoi(argv[2]),steps=atoi(argv[3]);mt19937 rng(seed);int t;cin>>t;for(int j=0;j<t;j++){int a;cin>>a;orig[a]=2;}for(int j=0;j<46-2*t;j++){int a;cin>>a;orig[a]=1;}
 for(int q=1;q<128;q++)for(int a=0;a<128;a++)signs[q][a]=1-2*__builtin_parity(q&a);
 int best=1e9;set<string> found;
 for(int r=0;r<rounds;r++){reset(r%5==0||best==1e9?orig:bestn); double wt=0.7+(r%7)*0.3; for(int s=0;s<steps;s++){
  double temp=0.08+2.7*pow(1.-double(s)/steps,2.);
  int oldC=C,oldF=F,a,b;do a=1+rng()%127;while(!n[a]);do b=1+rng()%127;while(b==a||n[b]==2);
  if(rng()%2==0){ // focus addition on a deficient q
   int q=1+rng()%127;for(int k=0;k<10&&cost(q)==0;k++)q=1+rng()%127;
   if(cost(q)>0){if(rng()%4==0&&n[q]<2&&q!=a)b=q;else{int c=1+rng()%127;for(int k=0;k<12&&(!n[c]||!(q^c)||n[q^c]==2||(q^c)==a);k++)c=1+rng()%127;if(n[c]&&(q^c)&&n[q^c]<2&&(q^c)!=a)b=q^c;}}
  }
  mod(a,-1);mod(b,1);double d=C-oldC+wt*(F-oldF);if(d>0&&generate_canonical<double,32>(rng)>=exp(-d/temp)){mod(b,-1);mod(a,1);continue;}
  int obj=C+F;if(obj<best){best=obj;copy(n,n+128,bestn);cerr<<"best "<<best<<" C "<<C<<" F "<<F<<" r "<<r<<" s "<<s<<" t "<<count(n+1,n+128,2)<<endl;}
  if(!obj){string key;for(int x:n)key+=char(x);if(found.insert(key).second){print();cerr<<"found "<<found.size()<<endl;}break;}
 } if(r%20==19)cerr<<"progress "<<r+1<<" best "<<best<<" found "<<found.size()<<endl;}
}
