#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;using W=uint64_t;using Mask=array<U,4>;
U All=~U(0),target[4],by[4][128],need;Mask covers[128];int sz[4]={16,8,8,8};vector<int>S;long long nodes,limit=1000000;int id;
int pc(U x){return __builtin_popcountll((W)x)+__builtin_popcountll((W)(x>>64));}int first(U x){return (W)x?__builtin_ctzll((W)x):64+__builtin_ctzll((W)(x>>64));}
U read(int n){U r=0;int x;for(int i=0;i<n;i++){cin>>x;r|=U(1)<<x;}assert(pc(r)==n);return r;}
U sum(U A,U B){U r=0;for(U a=A;a;a&=a-1)for(U b=B;b;b&=b-1)r|=U(1)<<(first(a)^first(b));return r;}
U shift(U A,int p){U r=0;for(U a=A;a;a&=a-1)r|=U(1)<<(first(a)^p);return r;}
bool dfs(Mask R,U allow,U D,int left){nodes++;if(nodes>limit)return false;int dm=pc(need&~D);
 if(dm>left*(int)S.size()+left*(left-1)/2)return false;
 bool complete=true;int minGain[4],sumR=0,capGain=0;for(int k=0;k<4;k++){int n=pc(R[k]);sumR+=n;capGain+=sz[k];if(n>sz[k]*left)return false;minGain[k]=max(0,n-sz[k]*(left-1));complete&=!n;}
 if(complete&&!dm){cout<<"WITNESS "<<id<<" ";for(int p:S)cout<<p<<",";cout<<endl;return true;}if(!left)return false;
 // prune candidates that fail per-obligation residual capacity.
 U allowed=0,unionMask[4]={};vector<int>v;
 for(U z=allow;z;z&=z-1){int p=first(z);bool ok=true;for(int k=0;k<4;k++)if(pc(covers[p][k]&R[k])<minGain[k]){ok=false;break;}if(!ok)continue;allowed|=U(1)<<p;for(int k=0;k<4;k++)unionMask[k]|=covers[p][k];
  if(S.size()>=3){U x=0;for(int a:S)x|=U(1)<<(a^p);v.push_back(pc(x&need&~D));}}
 if(pc(allowed)<left)return false;for(int k=0;k<4;k++)if(R[k]&~unionMask[k])return false;
 if(S.size()>=3){sort(v.rbegin(),v.rend());int z=left*(left-1)/2;for(int j=0;j<left;j++)z+=v[j];if(z<dm)return false;}
 if(complete){int d=first(need&~D);U C=0;for(int a:S)C|=U(1)<<(a^d);C&=allowed;
  for(U z=C;z;z&=z-1){int p=first(z);U D1=D;for(int a:S)D1|=U(1)<<(a^p);S.push_back(p);if(dfs(R,allowed&~(U(1)<<p),D1,left-1))return true;S.pop_back();}
  if(left>=2)for(U z=allowed;z;z&=z-1){int p=first(z),q=p^d;if(p>=q||!(allowed>>q&1))continue;U D1=D|(U(1)<<d);for(int a:S)D1|=(U(1)<<(a^p))|(U(1)<<(a^q));S.push_back(p);S.push_back(q);if(dfs(R,allowed&~((U(1)<<p)|(U(1)<<q)),D1,left-2))return true;S.pop_back();S.pop_back();}return false;
 }
 U C=0;int best=999;for(int k=0;k<4;k++)for(U z=R[k];z;z&=z-1){int x=first(z);U y=allowed&by[k][x];if(pc(y)<best){best=pc(y);C=y;if(best<=1)break;}}if(!C)return false;
 vector<pair<int,int>>L;for(U z=C;z;z&=z-1){int p=first(z);int s=0;for(int k=0;k<4;k++)s+=pc(R[k]&covers[p][k]);L.emplace_back(-s,p);}sort(L.begin(),L.end());
 for(auto [s,p]:L){allowed&=~(U(1)<<p);Mask R1=R;for(int k=0;k<4;k++)R1[k]&=~covers[p][k];U D1=D;for(int a:S)D1|=U(1)<<(p^a);S.push_back(p);if(dfs(R1,allowed,D1,left-1))return true;S.pop_back();if(nodes>limit)return false;}
 return false;
}
int main(int argc,char**argv){limit=atoll(argv[1]);int capcases=atoi(argv[2]),a,b;long long total=0,capped=0,ok=0,cases=0;U X=0;for(int x:{0,1,2,4,8,9,10,12})X|=U(1)<<x;
 while(cases<capcases&&cin>>id>>a>>b){U T=read(16),Y=read(8),Z=read(8);U tiles[4]={T,X,Y,Z};target[0]=All;target[1]=~sum(Y,Z);target[2]=~sum(X,Z);target[3]=~sum(X,Y);need=~(sum(T,T)|sum(X,X)|sum(Y,Y)|sum(Z,Z));memset(by,0,sizeof(by));
 for(int p=0;p<128;p++)for(int k=0;k<4;k++){covers[p][k]=shift(tiles[k],p)&target[k];for(U z=covers[p][k];z;z&=z-1)by[k][first(z)]|=U(1)<<p;}
 S.clear();nodes=0;bool ans=dfs({target[0],target[1],target[2],target[3]},All,0,10);total+=nodes;capped+=nodes>limit;ok+=ans;cases++;if(ans||nodes>limit)cerr<<"case "<<id<<" pair "<<a<<","<<b<<" nodes "<<nodes<<" found "<<ans<<" cap "<<(nodes>limit)<<endl;
 if(cases%100==0)cerr<<"cases "<<cases<<" total "<<total<<" capped "<<capped<<" found "<<ok<<endl;
 }
 cerr<<"FINAL cases "<<cases<<" nodes "<<total<<" capped "<<capped<<" found "<<ok<<endl;
}
