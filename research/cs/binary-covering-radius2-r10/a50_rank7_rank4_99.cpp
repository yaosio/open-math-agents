#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;using W=uint64_t;
int pc(U x){return __builtin_popcountll((W)x)+__builtin_popcountll((W)(x>>64));}int first(U x){return (W)x?__builtin_ctzll((W)x):64+__builtin_ctzll((W)(x>>64));}
U sum(U A,U B){U r=0;for(U a=A;a;a&=a-1)for(U b=B;b;b&=b-1)r|=U(1)<<(first(a)^first(b));return r;}
U shift(U A,int p){U r=0;for(U a=A;a;a&=a-1)r|=U(1)<<(first(a)^p);return r;}
U read(int n){U r=0;int x;for(int i=0;i<n;i++){cin>>x;r|=U(1)<<x;}assert(pc(r)==n);return r;}
struct Tile{U C,D,XC;int xc;bool sig;};
int main(){U X=0;for(int x:{0,1,2,4,8,9,10,12})X|=U(1)<<x;U DX=sum(X,X),All=~U(0);int id,n,m;long long profiles=0,tiles=0,pairs=0,internal=0,outer=0,final=0;
 while(cin>>id>>n>>m){U T=read(16),DT=sum(T,T);vector<U>L;for(int i=0;i<n;i++)L.push_back(read(8));map<U,bool>S;
 for(int i=0;i<m;i++){U C=read(9);if(pc(sum(X,C))>=56)S[C]=true;}
 for(U R:L)for(int p=0;p<128;p++)if(!(R>>p&1)){U C=shift(R,p)|1;if(!S.count(C)&&pc(sum(X,C))>=56)S[C]=false;}
 vector<Tile>A;for(auto [C,s]:S){U XC=sum(X,C);A.push_back({C,sum(C,C),XC,pc(XC),s});}tiles+=A.size();profiles++;
 for(U Y:L){U XY=sum(X,Y),D0=DT|DX|sum(Y,Y);int xy=pc(XY);if(xy<48)continue;
 vector<pair<int,U>>s1,s2;for(int i=0;i<(int)A.size();i++){U YS=sum(Y,A[i].C);if(pc(YS)<56)continue;if(A[i].sig)s1.emplace_back(i,YS);s2.emplace_back(i,YS);}
 for(auto [i,YC]:s1)for(auto [j,YD]:s2){if(A[j].sig&&j<i)continue;if(i==j)continue;auto C=A[i],D=A[j];if(C.xc+pc(YD)<128||D.xc+pc(YC)<128)continue;pairs++;
 if((D0|C.D|D.D)!=All)continue;internal++;
 U CD=sum(C.C,D.C);if(pc(CD)+xy<128)continue;outer++;
 U M1=~XY,M2=~C.XC,M3=~D.XC;
 bool ok=false;for(int p=0;p<128;p++)if(!(M1&~shift(CD,p))&&!(M2&~shift(YD,p))&&!(M3&~shift(YC,p))){ok=true;break;}
 if(ok){final++;cout<<"CANDIDATE "<<id<<" ";for(U A:{T,X,Y,C.C,D.C}){for(U z=A;z;z&=z-1)cout<<first(z)<<",";cout<<" ";}cout<<endl;}
 }
 }
 if(id%100==0)cerr<<"id "<<id<<" tiles "<<tiles<<" pairs "<<pairs<<" internal "<<internal<<" outer "<<outer<<" final "<<final<<endl;
 }
 cerr<<"profiles "<<profiles<<" tiles "<<tiles<<" pairs "<<pairs<<" internal "<<internal<<" outer "<<outer<<" final "<<final<<endl;
}
