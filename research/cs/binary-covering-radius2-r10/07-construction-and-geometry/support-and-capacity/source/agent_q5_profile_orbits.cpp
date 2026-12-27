#include <bits/stdc++.h>
using namespace std;using U=uint32_t;int R,K,NC,A[20],D[20],B[5],perm[120][32],np,origin;U Cmask,S;
vector<array<int,32>>stab;
void basisdfs(int k,int start,U span){if(k==5){int X[32]={};for(int i=0;i<5;i++)for(int j=0;j<(1<<i);j++)X[j+(1<<i)]=X[j]^B[i];
 int L[20],l=0;for(int j=0;j<32;j++)if(Cmask>>(X[j]^origin)&1u)L[l++]=j;assert(l==NC);
 for(int p=0;p<np;p++){U m=0;for(int j=0;j<NC;j++)m|=1u<<perm[p][L[j]];if(m!=Cmask)continue;array<int,32>map;for(int j=0;j<32;j++)map[X[j]^origin]=perm[p][j];stab.push_back(map);}return;}
 for(int i=start;i<=NC-(5-k);i++){int x=D[i];if(span>>x&1u)continue;U s=span;for(U z=span;z;z&=z-1)s|=1u<<(__builtin_ctz(z)^x);B[k]=x;basisdfs(k+1,i+1,s);}
}
int main(int argc,char**argv){R=atoi(argv[1]);K=3*R-50;NC=32-R;map<int,set<U>>pat;map<int,U>supp;int rep,x;while(cin>>rep){U m=0;for(int i=0;i<R;i++){cin>>x;m|=1u<<x;}supp[rep]=m;m=0;for(int i=0;i<K;i++){cin>>x;m|=1u<<x;}pat[rep].insert(m);}
 int pp[5]={0,1,2,3,4};do{for(int x=0;x<32;x++){int y=0;for(int i=0;i<5;i++)if(x>>i&1)y|=1<<pp[i];perm[np][x]=y;}np++;}while(next_permutation(pp,pp+5));
 for(auto&[rep,T]:pat){S=supp[rep];Cmask=~S;int i=0;for(U m=Cmask;m;m&=m-1)A[i++]=__builtin_ctz(m);assert(i==NC);stab.clear();for(int z=0;z<NC;z++){origin=A[z];for(int i=0;i<NC;i++)D[i]=A[i]^origin;basisdfs(0,0,1);}assert(stab.size()>0);
  int classes=0;int total=T.size();while(!T.empty()){U m=*T.begin();++classes;cout<<rep<<" ";for(U z=S;z;z&=z-1)cout<<__builtin_ctz(z)<<" ";for(U z=m;z;z&=z-1)cout<<__builtin_ctz(z)<<" ";cout<<endl;
   for(auto& a:stab){U w=0;for(U z=m;z;z&=z-1)w|=1u<<a[__builtin_ctz(z)];T.erase(w);}
  }
  cerr<<"rep "<<rep<<" stabilizer "<<stab.size()<<" profiles "<<total<<" classes "<<classes<<endl;
 }
}
