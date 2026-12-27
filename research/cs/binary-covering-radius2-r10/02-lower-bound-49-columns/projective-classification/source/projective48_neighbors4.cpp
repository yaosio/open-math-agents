#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;using S=array<int,16>;
int pairD[85][85][3];U PM[85][85],upper[85];set<S>out;
int first(U x){auto a=(uint64_t)x;return a?__builtin_ctzll(a):64+__builtin_ctzll((uint64_t)(x>>64));}
bool has(int x,int y,int p){auto &a=pairD[x][y];return a[0]==p||a[1]==p||a[2]==p;}
U atleast(U B[7],int L,U X,U Y){if(L<=0)return B[0]; if(L>6)return 0;U A=B[L];A|=B[L-1]&(X|Y);if(L>=2)A|=B[L-2]&X&Y;return A;}
void test4(U B[7],int L,U X,U Y,U Z,U&alive){
 if(L<=0)return;if(L>7){alive=0;return;}
 // A[w] + three incidence bits. For each count k at least k of those bits.
 U one=X|Y|Z,two=(X&Y)|(X&Z)|(Y&Z),three=X&Y&Z;
 U m=(L<=6?B[L]:0)|(L>=1&&L-1<=6?B[L-1]&one:0)|(L>=2&&L-2<=6?B[L-2]&two:0)|(L>=3&&L-3<=6?B[L-3]&three:0);
 alive&=m;
}
int main(){int n;cin>>n;vector<S>V(n);for(auto&s:V)for(int&x:s)cin>>x;for(int a=0;a<85;a++)for(int b=0;b<85;b++)for(int&i:pairD[a][b])cin>>i;
 for(int x=0;x<85;x++)for(int z=0;z<85;z++)if(x!=z)for(int p:pairD[x][z])PM[x][p]|=U(1)<<z;
 U ALL=(U(1)<<85)-1;for(int y=0;y<85;y++)upper[y]=ALL^((U(1)<<(y+1))-1);
 long long pairtests=0,thirdtests=0,raw=0,accepted=0;auto timer=chrono::steady_clock::now();
 for(auto S0:V){U pool=ALL;for(int x:S0)pool^=U(1)<<x;vector<int>PV;for(U a=pool;a;a&=a-1)PV.push_back(first(a));
  for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int k=j+1;k<16;k++)for(int l=k+1;l<16;l++){
   vector<int>R;for(int h=0;h<16;h++)if(h!=i&&h!=j&&h!=k&&h!=l)R.push_back(S0[h]);int m[85]={};for(int x:R)m[x]++;for(int x:R)for(int y:R)if(x<y)for(int p:pairD[x][y])m[p]++;
   vector<pair<int,int>>need;for(int p=0;p<85;p++)if(m[p]<4)need.push_back({p,4-m[p]});
   int add[85][85]={};for(int x:PV){add[x][x]++;for(int y:R)for(int p:pairD[x][y])add[x][p]++;}
   U B[85][7]={};for(auto [p,r]:need){B[p][0]=pool;for(int x:PV)for(int c=1;c<=6&&c<=add[x][p];c++)B[p][c]|=U(1)<<x;}
   sort(need.begin(),need.end(),[&](auto a,auto b){return a.second>b.second;});
   for(int x:PV)for(int y:PV)if(x<y){
    U zmask=pool&upper[y];if(__builtin_popcountll((uint64_t)zmask)+__builtin_popcountll((uint64_t)(zmask>>64))<2)continue;pairtests++;
    // A candidate third z must leave at most one additional pair incidence
    // plus the maximum fourth contribution obtainable anywhere in this pool.
    for(auto [p,r]:need){
     int L=r-add[x][p]-add[y][p]-has(x,y,p);if(L<=1)continue;
     U X=PM[x][p],Y=PM[y][p];int mx=0;
     for(int c=L-1;c>0;c--)if((atleast(B[p],c,X,Y)&zmask)){mx=c;break;}
     int req=L-1-mx;if(req>0)zmask&=atleast(B[p],req,X,Y);
     if(!zmask)break;
    }
    while(zmask){int z=first(zmask);zmask&=zmask-1;U alive=pool&upper[z];if(!alive)continue;thirdtests++;
     for(auto[p,r]:need){int L=r-add[x][p]-add[y][p]-add[z][p]-has(x,y,p)-has(x,z,p)-has(y,z,p);test4(B[p],L,PM[x][p],PM[y][p],PM[z][p],alive);if(!alive)break;}
     while(alive){int w=first(alive);alive&=alive-1;accepted++;vector<int>T=R;for(int a:{x,y,z,w})T.push_back(a);sort(T.begin(),T.end());S q;copy(T.begin(),T.end(),q.begin());out.insert(q);}
    }
   }
   raw+=69LL*68*67*66/24;
  }
 }
 for(auto S0:out){for(int x:S0)cout<<x<<" ";cout<<"\n";}
 cerr<<"raw quadruples "<<raw<<" tested first pairs "<<pairtests<<" tested triples "<<thirdtests<<" accept "<<accepted<<" distinct "<<out.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-timer).count()<<"\n";
}
