#include<bits/stdc++.h>
using namespace std;using M=__uint128_t;const M F=(M(1)<<81)-1;
int V[81][4];M A[81],B[81],D2[81];
int pc(M x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int first(M x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
template<class Fun>void en(M p,int k,M s,Fun&&fn){if(!k){fn(s);return;}while(pc(p)>=k){int j=first(p);M b=M(1)<<j;p^=b;en(p&A[j],k-1,s|b,fn);}}
int lo[10][10],hi[10][10],sl[10][55],sh[10][55];long long nodes=0;
int main(){
 for(int i=0;i<81;i++){int x=i;for(int j=3;j>=0;j--)V[i][j]=x%3,x/=3;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){int d=0;for(int k=0;k<4;k++)d+=V[i][k]!=V[j][k];if(d>=2)B[i]|=M(1)<<j;if(d>=3)A[i]|=M(1)<<j;if(d==2)D2[i]|=M(1)<<j;}
 for(int n=0;n<=9;n++)for(int m=0;m<=9;m++)lo[n][m]=INT_MAX,hi[n][m]=-1;
 for(int n=0;n<=9;n++)lo[n][0]=hi[n][0]=lo[0][n]=hi[0][n]=0;
 for(int n=0;n<=9;n++)for(int m=0;m<55;m++)sl[n][m]=INT_MAX,sh[n][m]=-1;for(int m=0;m<55;m++)sl[0][m]=sh[0][m]=0;
 for(int n=1;n<=9;n++){
  set<M> todo;en(A[0],n-1,1,[&](M s){todo.insert(s);});long long count=todo.size();int reps=0;
  while(!todo.empty()){
   M s=*todo.begin();reps++;array<int,4> pi{0,1,2,3};set<M> orb;
   do{for(int sign=0;sign<16;sign++)for(M z=s;z;z&=z-1){
    int o=first(z);M t=0;for(M y=s;y;y&=y-1){int x=first(y),j=0;for(int k=0;k<4;k++)j=3*j+((V[x][pi[k]]-V[o][pi[k]])*(1+(sign>>k&1))+6)%3;t|=M(1)<<j;}
    orb.insert(t);
   }}while(next_permutation(pi.begin(),pi.end()));
   for(M t:orb)assert(todo.erase(t)==1);
   M p=F;for(M y=s;y;y&=y-1)p&=B[first(y)];
   int w[81];for(int i=0;i<81;i++)w[i]=pc(s&D2[i]);
   vector<int> a;for(M z=p;z;z&=z-1)a.push_back(w[first(z)]);sort(a.begin(),a.end());
   int l=0,h=0;sl[n][0]=sh[n][0]=0;
   for(int j=1;j<=min(54,(int)a.size());j++){l+=a[j-1];h+=a[a.size()-j];sl[n][j]=min(sl[n][j],l);sh[n][j]=max(sh[n][j],h);}
   auto dfs=[&](auto&&self,M q,int m,int sum)->void{
    nodes++;lo[n][m]=min(lo[n][m],sum);hi[n][m]=max(hi[n][m],sum);
    if(m==n)return;
    while(q){int j=first(q);q^=M(1)<<j;self(self,q&A[j],m+1,sum+w[j]);}
   };
   dfs(dfs,p,0,0);
  }
  cout<<"root size "<<n<<" anchored "<<count<<" orbit reps "<<reps<<" total nodes "<<nodes<<endl;
 }
 for(int n=0;n<=9;n++)for(int m=0;m<n;m++)lo[m][n]=lo[n][m],hi[m][n]=hi[n][m];
 for(int n=0;n<=9;n++)for(int m=0;m<55;m++)cout<<"star "<<n<<" "<<m<<" "<<(sh[n][m]<0?-1:sl[n][m])<<" "<<sh[n][m]<<"\n";
 for(int n=0;n<=9;n++)for(int m=0;m<=9;m++)cout<<"cross "<<n<<" "<<m<<" "<<(hi[n][m]<0?-1:lo[n][m])<<" "<<hi[n][m]<<"\n";
}
