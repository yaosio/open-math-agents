#include<bits/stdc++.h>
using namespace std;
int n[128],tag[128],U[128][2],V[128][2],W[256],sg[256][256],orig[128],origTag[128],bestn[128],besttag[128],C,F,T;
int cost(int q){if(n[q]==2)return 0;int z=0;for(int h=0;h<2;h++)z+=max(0,(n[q]==1?2:4)-(n[q]==1?U[q][h]+V[q][h]:2*U[q][h]+V[q][h]));return z;}
int fw(int q){return max(0,abs(W[q])-16)/2;}
void mod(int a,int now,int newtag){int old=n[a],ot=tag[a];C-=cost(a); n[a]=now;tag[a]=newtag; C+=cost(a);T+=(now==2)-(old==2);
 for(int b=1;b<128;b++)if(b!=a&&n[b]){int q=a^b;C-=cost(q);
 if(old){if(old==1&&n[b]==1)V[q][ot^tag[b]]--;else U[q][ot^tag[b]]--;}
 if(now){if(now==1&&n[b]==1)V[q][newtag^tag[b]]++;else U[q][newtag^tag[b]]++;}C+=cost(q);}
 for(int q=1;q<256;q++){F-=fw(q);W[q]+=now*sg[q][a+128*newtag]-old*sg[q][a+128*ot];F+=fw(q);}
}
void reset(int *p,int *pt){fill(n,n+128,0);fill(tag,tag+128,0);memset(U,0,sizeof U);memset(V,0,sizeof V);for(int q=1;q<256;q++)W[q]=2+2*sg[q][128];n[0]=4;C=127*8;F=T=0;for(int a=1;a<128;a++)if(p[a])mod(a,p[a],pt[a]);}
void print(){cout<<T;for(int i=1;i<128;i++)if(n[i]==2)cout<<" "<<i;for(int i=1;i<128;i++)if(n[i]==1)cout<<" "<<i;cout<<" |";for(int i=1;i<128;i++)if(n[i]==2)cout<<" "<<tag[i];for(int i=1;i<128;i++)if(n[i]==1)cout<<" "<<tag[i];cout<<endl;}
int main(int argc,char**argv){int seed=atoi(argv[1]),rounds=atoi(argv[2]),steps=atoi(argv[3]);mt19937 rng(seed);int t;cin>>t;vector<int> labs;for(int j=0;j<t;j++){int a;cin>>a;orig[a]=2;labs.push_back(a);}for(int j=0;j<46-2*t;j++){int a;cin>>a;orig[a]=1;labs.push_back(a);}string bar;cin>>bar;for(int a:labs){int h;cin>>h;origTag[a]=h;}
 for(int q=1;q<256;q++)for(int a=0;a<256;a++)sg[q][a]=1-2*__builtin_parity(q&a);
 int best=1e9;set<string> found;
 for(int r=0;r<rounds;r++){reset(r%5==0||best==1e9?orig:bestn,r%5==0||best==1e9?origTag:besttag); double wt=0.5+(r%7)*0.5; if(C+F<best){best=C+F;copy(n,n+128,bestn);copy(tag,tag+128,besttag);cerr<<"initial "<<best<<" C "<<C<<" F "<<F<<endl;}
 for(int s=0;s<steps;s++){
 double temp=0.03+(0.3+0.15*(r%7))*pow(1.-double(s)/steps,2.);
 int oldC=C,oldF=F,oldT=T,a,b,at,bt,an,bn;do a=1+rng()%127;while(!n[a]);an=n[a];at=tag[a];
 bool flip=rng()%4==0;
 if(flip){b=a;mod(a,an,at^1);}else{
 do b=1+rng()%127;while(b==a||n[b]==2);bn=n[b];bt=tag[b];int nt=bn?bt:rng()%2;
 if(T==1&&an==2&&bn==0)continue;
 if(F&&rng()%2==0){int q=1+rng()%255;for(int i=0;i<25&&!fw(q);i++)q=1+rng()%255;
 if(fw(q)&&((W[q]>0?1:-1)*sg[q][a+128*at]>0)){for(int i=0;i<16;i++){int b2=1+rng()%127,bn2=n[b2],bt2=tag[b2],nt2=bn2?bt2:rng()%2;
 if(b2!=a&&bn2<2&&!(T==1&&an==2&&bn2==0)&&!(T==11&&an==1&&bn2==1)&&(W[q]>0?1:-1)*sg[q][b2+128*nt2]<0){b=b2;bn=bn2;bt=bt2;nt=nt2;break;}}}}
 
 if(T==11&&an==1&&bn==1)continue;
 mod(a,an-1,at);mod(b,bn+1,nt);
 }
 double d=C-oldC+wt*(F-oldF);if(d>0&&generate_canonical<double,32>(rng)>=exp(-d/temp)){if(flip)mod(a,an,at);else{mod(b,bn,bt);mod(a,an,at);}continue;}
 int obj=C+F;if(T<1||T>11)abort();if(obj<best){best=obj;copy(n,n+128,bestn);copy(tag,tag+128,besttag);cerr<<"best "<<best<<" C "<<C<<" F "<<F<<" r "<<r<<" s "<<s<<" t "<<T<<endl;}
 if(!obj){string key;for(int i=0;i<128;i++)key+=char(n[i]?n[i]+2*tag[i]:0);if(found.insert(key).second){print();cerr<<"found "<<found.size()<<endl;}break;}
 }if(r%10==9)cerr<<"progress "<<r+1<<" best "<<best<<" found "<<found.size()<<endl;}
}
