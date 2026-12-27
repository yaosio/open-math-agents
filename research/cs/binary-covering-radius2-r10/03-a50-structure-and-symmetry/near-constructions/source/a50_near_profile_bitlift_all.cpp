#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int n[64],cap[64],slack[64],g[64],ma[64],part[64],res[64],normLo,normHi,norm,normmin,normmax;
U rows[64],singleMask,activeMask,diff[64];vector<int> support,ms,order,freebits;
vector<int> opt[64];bool assigned[64],found,capped;long long partries,nodes,lim=2000000;int initialrank;long long modreject,modleaves,quadleaves,quadprunes,valid;U linQ[64],qq[64][64],remQ[65],der[64],constQ;vector<U> nullR;vector<int> eqQ;
int pc(U x){return __builtin_popcountll(x);}
inline U perm(U x,int q){if(q&1)x=((x&0x5555555555555555ULL)<<1)|((x&0xaaaaaaaaaaaaaaaaULL)>>1);if(q&2)x=((x&0x3333333333333333ULL)<<2)|((x&0xccccccccccccccccULL)>>2);if(q&4)x=((x&0x0f0f0f0f0f0f0f0fULL)<<4)|((x&0xf0f0f0f0f0f0f0f0ULL)>>4);if(q&8)x=((x&0x00ff00ff00ff00ffULL)<<8)|((x&0xff00ff00ff00ff00ULL)>>8);if(q&16)x=((x&0x0000ffff0000ffffULL)<<16)|((x&0xffff0000ffff0000ULL)>>16);if(q&32)x=(x<<32)|(x>>32);return x;}
void add(U x){for(int i=63;i>=0;i--)if(x>>i&1){if(rows[i])x^=rows[i];else{rows[i]=x;return;}}}
U complete(U v){for(int i=0;i<64;i++)if(rows[i]&&(pc(rows[i]&v)&1))v^=1ULL<<i;return v;}
bool verify(){
 int w[64];copy(g,g+64,w);for(int h=1;h<64;h*=2)for(int i=0;i<64;i+=2*h)for(int j=i;j<i+h;j++){int a=w[j],b=w[j+h];w[j]=a+b;w[j+h]=a-b;}
 for(int x:w)if(abs(x)>16)return false;
 return true;
}
void dfs(int pos,int ns,int mi,int mx){
 if(++nodes>lim){capped=true;return;}
 if(ns+mi>normHi||ns+mx<normLo)return;
 if(pos==(int)ms.size()){if(verify()){found=true;if(++valid>200000){capped=true;return;}cout<<"LIFT";for(int z:g)cout<<" "<<z;cout<<endl;}return;}
 int a=ms[pos],oldma=ma[a],mini=100;for(int v:opt[a])mini=min(mini,v*v);
 for(int v:opt[a]){
  bool ok=true;int av=abs(v);g[a]=v;
  for(int b:support)if(a!=b){int q=a^b;if(assigned[b]){part[q]+=v*g[b];res[q]-=oldma*abs(g[b]);}else res[q]-=(oldma-av)*ma[b];if(abs(part[q])>slack[q]+res[q])ok=false;}
  assigned[a]=true;ma[a]=av;
  if(ok)dfs(pos+1,ns+v*v,mi-mini,mx-oldma*oldma);
  assigned[a]=false;ma[a]=oldma;
  for(int b:support)if(a!=b){int q=a^b;if(assigned[b]){part[q]-=v*g[b];res[q]+=oldma*abs(g[b]);}else res[q]+=(oldma-av)*ma[b];}
  if(capped)return;
 }
}
void test(U c){
 if(++partries>lim){capped=true;return;}
 U neg=c&singleMask,pos=singleMask^neg;fill(g,g+64,0);fill(assigned,assigned+64,false);fill(ma,ma+64,0);
 for(int a:support){if(n[a]==1){g[a]=(c>>a&1)?-1:1;ma[a]=1;assigned[a]=true;}else{opt[a].clear();for(int z=0;z<=n[a];z++)if((z&1)==(c>>a&1))opt[a].push_back(n[a]-2*z);ma[a]=0;for(int v:opt[a])ma[a]=max(ma[a],abs(v));}}
 int ns=pc(singleMask),low=0,high=0;
 for(int a:ms){int l=100;for(int v:opt[a])l=min(l,v*v);low+=l;high+=ma[a]*ma[a];}
 if(ns+low>normHi||ns+high<normLo)return;
 for(int q:order){
  part[q]=pc(singleMask&perm(singleMask,q))/2-2*pc(neg&perm(pos,q));int r=0;
  for(int a:ms){int b=a^q;if(!n[b])continue;if(n[b]==1||a<b)r+=ma[a]*ma[b];}
  res[q]=r;if(abs(part[q])>slack[q]+r)return;
 }
 // Modulo-eight constraints: one more binary count bit per nonsingle fibre.
 int m=ms.size();unsigned var=0,eq[32]={};for(int i=0;i<m;i++)if(opt[ms[i]].size()>1)var|=1u<<i;
 auto add8=[&](unsigned mask,int rhs){mask&=var;unsigned z=mask|(unsigned(rhs)<<31);
  for(int i=m-1;i>=0;i--)if(z>>i&1){if(eq[i])z^=eq[i];else{eq[i]=z;return true;}}
  return !(z>>31);
 };
 for(int q:order){
  int sb=part[q];unsigned mask=0;
  for(int i=0;i<m;i++){int a=ms[i],b=a^q;if(!n[b])continue;
   if(n[b]&1)mask|=1u<<i;
   if(n[b]==1)sb+=opt[a][0]*g[b];
   else if(a<b)sb+=opt[a][0]*opt[b][0];
  }
  int residue=-1;
  for(int r=-slack[q];r<=slack[q];r++)if(((r-sb)&3)==0){int v=(r-sb)&7;if(residue<0)residue=v;else if(residue!=v){residue=8;break;}}
  if(residue<0|| (residue<8&&!add8(mask,residue/4))){modreject++;return;}
 }
 vector<int> fv;for(int i=0;i<m;i++)if((var>>i&1)&&!eq[i])fv.push_back(i);
 vector<vector<int>> backup;for(int a:ms)backup.push_back(opt[a]);
 for(unsigned z=0;z<(1u<<fv.size())&&!capped;z++){
  unsigned t=0;for(int i=0;i<(int)fv.size();i++)if(z>>i&1)t|=1u<<fv[i];
  for(int i=0;i<m;i++)if(eq[i]&&((__builtin_popcount(eq[i]&t)&1)!=int(eq[i]>>31)))t^=1u<<i;
  modleaves++;int mi=0,mx=0;
  for(int i=0;i<m;i++){int a=ms[i];opt[a].clear();for(int j=0;j<(int)backup[i].size();j++)if((j&1)==(t>>i&1))opt[a].push_back(backup[i][j]);assert(!opt[a].empty());int l=100;ma[a]=0;for(int v:opt[a]){l=min(l,v*v);ma[a]=max(ma[a],abs(v));}mi+=l;mx+=ma[a]*ma[a];}
  if(ns+mi>normHi||ns+mx<normLo)continue;
  bool good=true;
  for(int q:order){int r=0;for(int a:ms){int b=a^q;if(!n[b])continue;if(n[b]==1||a<b)r+=ma[a]*ma[b];}res[q]=r;if(abs(part[q])>slack[q]+r){good=false;break;}}
  if(good)dfs(0,ns,mi,mx);
 }
 
}
// For all exact/one-spare quotient differences, the mod8 equation is
// linear in the next population bit. Project out that bit once, leaving
// constant, linear and quadratic constraints on the parity code itself.
U qeval(U c){
 U bvec=0;
 for(int k=0;k<(int)eqQ.size();k++){
  int q=eqQ[k],sb=0;
  for(int a:support){int b=a^q;if(a<b&&n[b])sb+=(n[a]-2*int(c>>a&1))*(n[b]-2*int(c>>b&1));}
  int r=slack[q]==0?0:((sb&3)==1?1:-1);
  assert(((r-sb)&3)==0);bvec|=U(((r-sb)>>2)&1)<<k;
 }
 U v=0;for(int i=0;i<(int)nullR.size();i++)v|=U(pc(bvec&nullR[i])&1)<<i;return v;
}
void makeq(){
 eqQ.clear();nullR.clear();U rr[64]={},rrtag[64]={};
 for(int q=1;q<64;q++)if(slack[q]<=1){int k=eqQ.size();eqQ.push_back(q);U x=0,tag=1ULL<<k;
  for(int a:ms)if(n[a^q]&1)x|=1ULL<<a;
  for(int i=63;i>=0;i--)if(x>>i&1){if(rr[i])x^=rr[i],tag^=rrtag[i];else{rr[i]=x;rrtag[i]=tag;break;}}
  if(!x)nullR.push_back(tag);
 }
 constQ=qeval(0);int d=freebits.size();fill(linQ,linQ+64,0);
 for(int i=0;i<d;i++)linQ[i]=qeval(diff[i])^constQ;
 for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)qq[i][j]=qq[j][i]=qeval(diff[i]^diff[j])^linQ[i]^linQ[j]^constQ;
 remQ[d]=0;for(int i=d-1;i>=0;i--){remQ[i]=remQ[i+1];for(int j=i+1;j<d;j++)remQ[i]|=qq[i][j];}
 copy(linQ,linQ+64,der);
 // Check an independent sample of evaluations of compiled quadratic form.
 mt19937_64 rng(777);for(int z=0;z<32;z++){U x=rng()&((1ULL<<d)-1),c=0,v=constQ;for(int i=0;i<d;i++)if(x>>i&1){c^=diff[i];v^=linQ[i];for(int j=0;j<i;j++)if(x>>j&1)v^=qq[i][j];}assert(v==qeval(c));}
}
void rec(int i,U c,U v){
 if(capped)return;int d=freebits.size();
 U live=remQ[i];for(int j=i;j<d;j++)live|=der[j];
 if(v&~live){quadprunes++;return;}
 if(i==d){quadleaves++;test(c);return;}
 rec(i+1,c,v);
 if(capped)return;
 for(int j=i+1;j<d;j++)der[j]^=qq[i][j];
 rec(i+1,c^diff[i],v^der[i]);
 for(int j=i+1;j<d;j++)der[j]^=qq[i][j];
}

int main(int argc,char**argv){if(argc>1)lim=stoll(argv[1]);string tag;int id=0;
 while(cin>>tag){if(tag!="PROFILE")return 1;for(int &x:n)cin>>x;
  support.clear();ms.clear();singleMask=activeMask=0;fill(rows,rows+64,0);
  for(int a=0;a<64;a++)if(n[a]){support.push_back(a);activeMask|=1ULL<<a;if(n[a]==1)singleMask|=1ULL<<a;else ms.push_back(a);}
  for(int q=0;q<64;q++){int sum=0;for(int a=0;a<64;a++)sum+=n[a]*n[a^q];cap[q]=(sum-(q?0:50))/2;slack[q]=cap[q]-16;
   if(cap[q]==(q?16:15)){U r=0;for(int a:support)if(q?(n[a^q]&1):!(n[a]&1))r|=1ULL<<a;add(r);}
  }
  // Affine shear normalisation of independent odd fibre centroids.
  int bas[7]={};for(int a:support)if(n[a]&1){int x=64|a;for(int j=6;j>=0;j--)if(x>>j&1){if(bas[j])x^=bas[j];else{bas[j]=x;add(1ULL<<a);break;}}}
  freebits.clear();for(int a:support)if(!rows[a])freebits.push_back(a);
  for(int i=0;i<(int)freebits.size();i++)diff[i]=complete(1ULL<<freebits[i]);
  normLo=50+2*(14-cap[0]);normHi=50+2*(cap[0]-16);
  order.clear();for(int q=1;q<64;q++)order.push_back(q);
  auto bound=[&](int q){int r=slack[q];for(int a:ms){int b=a^q;if(n[b]==1||a<b)r+=n[a]*n[b];}return r;};
  sort(order.begin(),order.end(),[&](int a,int b){return bound(a)<bound(b);});
  sort(ms.begin(),ms.end(),[](int a,int b){return n[a]>n[b];});
  found=capped=false;partries=nodes=modreject=modleaves=quadleaves=quadprunes=valid=0;makeq();rec(0,0,constQ);
  cout<<"profile "<<id++<<" free "<<freebits.size()<<" parity "<<partries<<" nodes "<<nodes<<" modreject "<<modreject<<" modleaves "<<modleaves<<" quads "<<nullR.size()<<" quadprunes "<<quadprunes<<" valid "<<valid<<" "<<(capped?"CAP":found?"YES":"NO")<<endl;
 }
}
