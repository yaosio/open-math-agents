#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;using W=uint64_t;
int pc(U x){return __builtin_popcountll((W)x)+__builtin_popcountll((W)(x>>64));}
int first(U x){return (W)x?__builtin_ctzll((W)x):64+__builtin_ctzll((W)(x>>64));}
U ball[128],Cby[128],need,All=~U(0),syndMask[8];int synd[128];U Dmask[128];int initp;
long long nodes=0,limit=10000000,prune[6]={};int maxdepth=0;vector<int>S;
bool rec(U cov,U allowed,U D,int left){
 nodes++;if(nodes>limit)return false;maxdepth=max(maxdepth,(int)S.size());int missing=128-pc(cov),req=pc(need&~D);
 if(missing>8*left||req>left*(int)S.size()+left*(left-1)/2){prune[0]++;return false;}
 U forbidden=0;int saturated[8],ns=0;
 for(int z=0;z<8;z++){int m=16-pc(cov&syndMask[z]);if(m>left){prune[5]++;return false;}if(m==left){saturated[ns++]=z;for(U c=cov&syndMask[z];c;c&=c-1)forbidden|=Cby[first(c)];}}
 allowed&=~forbidden;
 if(pc(allowed)<left){prune[5]++;return false;}
 if(!left){if(!missing&&!req){cout<<"WITNESS ";for(int p:S)cout<<p<<" ";cout<<endl;return true;}return false;}
 // Any new point must not consume more overlap than remaining slack.
 int minGain=max(0,missing-8*(left-1)),maxGain=0;U allowed2=0;
 vector<int>dg;for(U z=allowed;z;z&=z-1){int p=first(z),g=pc(ball[p]&~cov);if(g<minGain)continue;allowed2|=U(1)<<p;maxGain=max(maxGain,g);
  if(S.size()>=9){U v=0;for(int a:S)v|=U(1)<<(a^p);dg.push_back(pc(v&need&~D));}}
 allowed=allowed2;
 if(missing>maxGain*left||pc(allowed)<left){prune[1]++;return false;}
 // Two fully saturated target cosets must have a matching of all remaining positions.
 if(ns>=2&&left<=12){
  int a=saturated[0],b=saturated[1],L[16],R[16],li=0,ri=0;
  for(U z=syndMask[a]&~cov;z;z&=z-1)L[li++]=first(z);
  for(U z=syndMask[b]&~cov;z;z&=z-1)R[ri++]=first(z);
  assert(li==left&&ri==left);int adj[16]={},mat[16];fill(mat,mat+16,-1);
  for(int i=0;i<li;i++)for(int j=0;j<ri;j++)if(allowed&Cby[L[i]]&Cby[R[j]])adj[i]|=1<<j;
  function<bool(int,int&)>aug=[&](int i,int&vis){for(int z=adj[i]&~vis;z;z&=z-1){int j=__builtin_ctz((unsigned)z);if(vis>>j&1)continue;vis|=1<<j;if(mat[j]<0||aug(mat[j],vis)){mat[j]=i;return true;}}return false;};
  for(int i=0;i<li;i++){int vis=0;if(!aug(i,vis)){prune[5]++;return false;}}
 }
 if(S.size()>=9){sort(dg.rbegin(),dg.rend());int upper=left*(left-1)/2;for(int i=0;i<left;i++)upper+=dg[i];if(upper<req){prune[2]++;return false;}}
 if(!missing&&!req){cout<<"EARLY_WITNESS";for(int p:S)cout<<" "<<p;cout<<endl;return true;}
 if(!missing){ // choose uncovered required difference, if possible. Branch on new-old or new-new.
  U R=need&~D;if(!R)return false;int d=first(R);U candidates=0;
  for(int a:S)candidates|=(U(1)<<(a^d));candidates&=allowed;
  for(U z=candidates;z;z&=z-1){int p=first(z);U v=D;for(int a:S)v|=U(1)<<(a^p);S.push_back(p);if(rec(cov|ball[p],allowed&~(U(1)<<p),v,left-1))return true;S.pop_back();}
  if(left>=2)for(U z=allowed;z;z&=z-1){int p=first(z),b=p^d;if(p>=b||!(allowed>>b&1))continue;U v=D;for(int a:S)v|=(U(1)<<(a^p))|(U(1)<<(a^b));v|=U(1)<<d;S.push_back(p);S.push_back(b);if(rec(cov|ball[p]|ball[b],allowed&~((U(1)<<p)|(U(1)<<b)),v,left-2))return true;S.pop_back();S.pop_back();}
  return false;
 }
 // For a still-missing difference, ensure at least one potential pair can cover.
 if(S.size()>=10){for(U z=need&~D;z;z&=z-1){int d=first(z);bool possible=false;for(int a:S)if(allowed>>(a^d)&1){possible=true;break;}if(!possible){for(U u=allowed;u;u&=u-1)if(allowed>>(first(u)^d)&1){possible=true;break;}}if(!possible){prune[3]++;return false;}}}
 U cand=0;int best=999;for(U z=~cov;z;z&=z-1){int x=first(z);U C=allowed&Cby[x];int n=pc(C);if(n<best){best=n;cand=C;if(n<=1)break;}}
 if(!cand){prune[4]++;return false;}
 vector<pair<int,int>>L;for(U z=cand;z;z&=z-1){int p=first(z);U v=0;for(int a:S)v|=U(1)<<(a^p);L.emplace_back(-pc(ball[p]&~cov)*16-pc(v&need&~D),p);}sort(L.rbegin(),L.rend());
 for(auto [val,p]:L){allowed&=~(U(1)<<p);U v=D;for(int a:S)v|=U(1)<<(a^p);S.push_back(p);if(rec(cov|ball[p],allowed,v,left-1))return true;S.pop_back();if(nodes>limit)return false;}
 return false;
}
int main(int argc,char**argv){initp=atoi(argv[1]);limit=atoll(argv[2]);int T[8]={0,1,2,4,8,16,32,64};U D=0;for(int x=0;x<128;x++){int k=0;for(int i=0;i<7;i++)if(x>>i&1)k^=i+1;synd[x]=k;syndMask[k]|=U(1)<<x;if(!k)D|=U(1)<<x;for(int y:T){ball[x]|=U(1)<<(x^y);Cby[x^y]|=U(1)<<x;}}
 for(int x:T)for(int y:T)D|=U(1)<<(x^y);need=~D;assert(pc(need)==84);S={0,initp};
 bool ans=rec(ball[0]|ball[initp],All&~(U(1)|U(1)<<initp),U(1)<<initp,16);
 cerr<<"h "<<initp<<" nodes "<<nodes<<" cap "<<(nodes>limit)<<" found "<<ans<<" maxdepth "<<maxdepth<<" prunes ";for(long long x:prune)cerr<<x<<",";cerr<<endl;
}
