#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int B[32],T[32],C[32],D[32],X[32],Y[32],H[32][32];
set<array<int,64>> seen;long long examined,pass,valid;int best=0;
void assess(int id,int side,int a,int b){
 int *V=side?T:B,*O=side?B:T;
 // Check only the already-deficient cells/directions first.
 for(int g=0;g<32;g++)if(C[g]<16&&C[g]+O[g^b]-O[g^a]<16)return;
 for(int d=1;d<32;d++)if(D[d]<16&&D[d]+V[d^b]-V[d^a]-(d==(a^b))<16)return;
 examined++;int tight=0;
 for(int g=0;g<32;g++){int n=C[g]+O[g^b]-O[g^a];if(n<16)return;tight+=n==16;}
 for(int d=1;d<32;d++)if(D[d]+V[d^b]-V[d^a]-(d==(a^b))<16)return;
 pass++;
 for(int u=1;u<32;u++){int dx=H[u][b]-H[u][a];int x=X[u]+(!side?dx:0),y=Y[u]+(side?dx:0);if(abs(x)+abs(y)>18)return;}
 valid++;V[a]--;V[b]++;array<int,64>P;copy(B,B+32,P.begin());copy(T,T+32,P.begin()+32);
 if(seen.insert(P).second){cout<<"KEEP "<<id<<" side "<<side<<" from "<<a<<" to "<<b<<" tight "<<tight<<" B ";for(int x:B)cout<<x<<",";cout<<" T ";for(int x:T)cout<<x<<",";cout<<"\n";best=max(best,tight);}
 V[a]++;V[b]--;
}
int main(){
 for(int u=0;u<32;u++)for(int j=0;j<32;j++)H[u][j]=__builtin_parity(u&j)?-1:1;
 int id,score;long long profiles=0,moves=0;
 while(cin>>id>>score){
  fill(B,B+32,0);B[0]=6;for(int i=0;i<13;i++){int v;cin>>v;B[v]++;}for(int&v:T)cin>>v;
  for(int g=0;g<32;g++){C[g]=D[g]=X[g]=Y[g]=0;for(int j=0;j<32;j++){C[g]+=B[j]*T[g^j];D[g]+=B[j]*B[g^j]+T[j]*T[g^j];X[g]+=H[g][j]*B[j];Y[g]+=H[g][j]*T[j];}D[g]/=2;}
  for(int s=0;s<2;s++){int*V=s?T:B;for(int a=s?0:1;a<32;a++)if(V[a])for(int b=s?0:1;b<32;b++)if(a!=b){moves++;assess(id,s,a,b);}}
  profiles++;
 }
 cerr<<"profiles "<<profiles<<" moves "<<moves<<" after deficient filter "<<examined<<" full capacity "<<pass<<" Fourier cap "<<valid<<" unique "<<seen.size()<<" max tight "<<best<<"\n";
}
