#include<bits/stdc++.h>
using namespace std;
int Y[25],X[25],C[32][32],bestX[25],tabu[25][32],cur;
int can(int x,int d){return min(x,x^d);}
int update(int d,int x,int delta){int b=C[d][x];C[d][x]+=delta;return (C[d][x]==0)-(b==0);}
int move(int i,int z,bool commit){int old=X[i],delta=0;if(old==z)return 0;
 for(int j=0;j<25;j++)if(j!=i&&Y[i]!=Y[j]){int d=Y[i]^Y[j];delta+=update(d,can(old^X[j],d),-1);delta+=update(d,can(old^X[j]^Y[i],d),-1);delta+=update(d,can(z^X[j],d),1);delta+=update(d,can(z^X[j]^Y[i],d),1);}
 if(commit){X[i]=z;cur+=delta;}
 else{for(int j=0;j<25;j++)if(j!=i&&Y[i]!=Y[j]){int d=Y[i]^Y[j];update(d,can(z^X[j],d),-1);update(d,can(z^X[j]^Y[i],d),-1);update(d,can(old^X[j],d),1);update(d,can(old^X[j]^Y[i],d),1);}}
 return delta;
}
void setup(){memset(C,0,sizeof(C));for(int i=0;i<25;i++)for(int j=0;j<i;j++)if(Y[i]!=Y[j]){int d=Y[i]^Y[j];C[d][can(X[i]^X[j],d)]++;C[d][can(X[i]^X[j]^Y[i],d)]++;}cur=0;for(int d=1;d<32;d++)for(int x=0;x<32;x++)if(can(x,d)==x)cur+=C[d][x]==0;}
int main(int argc,char**argv){int steps=atoi(argv[1]),trials=atoi(argv[2]),id=0,global=999;mt19937 rng(20261227);
 while(cin>>Y[0]){for(int i=1;i<25;i++)cin>>Y[i];for(int trial=0;trial<trials;trial++){X[0]=0;X[1]=2;X[2]=4;X[3]=8;for(int i=4;i<25;i++)X[i]=can(rng()%32,Y[i]);setup();memset(tabu,0,sizeof(tabu));int best=cur,last=0;copy(X,X+25,bestX);
 for(int t=1;t<=steps;t++){if(cur<best){best=cur;copy(X,X+25,bestX);last=t;}if(cur<global){global=cur;cerr<<"best "<<global<<" profile "<<id<<" step "<<t<<endl;}if(cur==0){cout<<"WITNESS ";for(int i=0;i<25;i++)cout<<(Y[i]*32+X[i])<<" "<<(Y[i]*32+(X[i]^Y[i]))<<" ";cout<<endl;return 0;}
 if(t-last>200){copy(bestX,bestX+25,X);setup();for(int j=0;j<3;j++){int i=4+rng()%21;move(i,can(rng()%32,Y[i]),true);}last=t;memset(tabu,0,sizeof(tabu));continue;}
 int d=-1,h=-1,cnt=0;for(int q=1;q<32;q++)for(int x=0;x<32;x++)if(can(x,q)==x&&!C[q][x]&&rng()%++cnt==0){d=q;h=x;}
 int bi=-1,bp=-1,bv=999,n=0;
 for(int i=4;i<25;i++)for(int j=0;j<25;j++)if((Y[i]^Y[j])==d){for(int z0:{h^X[j],h^X[j]^d,h^X[j]^Y[i],h^X[j]^Y[i]^d}){int z=can(z0,Y[i]);if(z==X[i])continue;int v=move(i,z,false);if(tabu[i][z]>t&&cur+v>=best)continue;if(v<bv){bi=i;bp=z;bv=v;n=1;}else if(v==bv&&rng()%++n==0){bi=i;bp=z;}}}
 if(bi<0){bi=4+rng()%21;bp=can(rng()%32,Y[bi]);}
 int old=X[bi];move(bi,bp,true);tabu[bi][old]=t+4+rng()%9;
 }
 cout<<"RESULT "<<id<<" trial "<<trial<<" score "<<best<<" ";for(int i=0;i<25;i++)cout<<(Y[i]*32+bestX[i])<<" "<<(Y[i]*32+(bestX[i]^Y[i]))<<" ";cout<<endl;
 }id++;}
}
