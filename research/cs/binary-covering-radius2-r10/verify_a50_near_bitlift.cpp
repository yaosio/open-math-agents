#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int pc(U a){return __builtin_popcountll(a);}int n[64],g[64],C[64],lo,hi;U R[64],diff[64],lin[64],Q[64][64];vector<int>S,MS,ord,freev;
vector<pair<int,int>> pairs[64];vector<int> opt[64];uint64_t trials,ccount;set<array<int,64>> valid;
void add(U x){while(x){int i=63-__builtin_clzll(x);if(R[i])x^=R[i];else{R[i]=x;break;}}}
U complete(U x){for(int i=0;i<64;i++)if(R[i]&&(pc(R[i]&x)&1))x^=1ULL<<i;return x;}
void enumerate(int i,int norm){
 if(norm>hi)return;
 if(i==(int)MS.size()){
  trials++;if(norm<lo)return;
  for(int q:ord){int v=0;for(auto [a,b]:pairs[q])v+=g[a]*g[b];if(abs(v)>C[q]-16)return;}
  for(int q=0;q<64;q++){int v=0;for(int a:S)v+=(pc(q&a)&1)?-g[a]:g[a];if(abs(v)>16)return;}
  array<int,64> z;copy(g,g+64,z.begin());valid.insert(z);return;
 }
 int a=MS[i];for(int v:opt[a]){g[a]=v;enumerate(i+1,norm+v*v);}
}
void test(U c){
 ccount++;fill(g,g+64,0);int norm=0;
 for(int a:S){if(n[a]==1){g[a]=(c>>a&1)?-1:1;norm++;}else{opt[a].clear();for(int k=0;k<=n[a];k++)if((k&1)==int(c>>a&1))opt[a].push_back(n[a]-2*k);}}
 enumerate(0,norm);
}
int main(){
 string label;int id=0;
 while(cin>>label){if(label!="PROFILE")return 1;for(int &x:n)cin>>x;fill(R,R+64,0);S.clear();MS.clear();freev.clear();ord.clear();valid.clear();
  for(int a=0;a<64;a++)if(n[a]){S.push_back(a);if(n[a]>1)MS.push_back(a);}
  for(int q=0;q<64;q++){
   pairs[q].clear();int count=0;U row=0;
   if(!q){for(int a:S){count+=n[a]*(n[a]-1)/2;if(n[a]%2==0)row|=1ULL<<a;}}
   else for(int a:S){int b=a^q;if(n[b]&1)row|=1ULL<<a;if(a<b&&n[b]){pairs[q].emplace_back(a,b);count+=n[a]*n[b];}}
   C[q]=count;if(count==(q?16:15))add(row);
   if(q)ord.push_back(q);
  }
  sort(ord.begin(),ord.end(),[](int a,int b){return C[a]<C[b];});
  int bas[7]={};for(int a:S)if(n[a]&1){int u=64|a;for(int i=6;i>=0;i--)if(u>>i&1){if(bas[i])u^=bas[i];else{bas[i]=u;add(1ULL<<a);break;}}}
  for(int a:S)if(!R[a])freev.push_back(a);
  int d=freev.size();for(int i=0;i<d;i++)diff[i]=complete(1ULL<<freev[i]);
  U coeff[64]={};for(int a:S)for(int i=0;i<d;i++)if(diff[i]>>a&1)coeff[a]|=1ULL<<i;
  // Eliminate the next population bit for all q with C(q)=16 or17.
  vector<int> eq;vector<U> nulls;U row[64]={},tags[64]={};
  for(int q=1;q<64;q++)if(C[q]<=17){int k=eq.size();eq.push_back(q);U r=0,tag=1ULL<<k;for(int a:MS)if(n[a^q]&1)r|=1ULL<<a;
   while(r){int i=63-__builtin_clzll(r);if(row[i])r^=row[i],tag^=tags[i];else{row[i]=r;tags[i]=tag;break;}}
   if(!r)nulls.push_back(tag);
  }
  fill(lin,lin+64,0);for(auto& a:Q)fill(a,a+64,0);
  for(int k=0;k<(int)eq.size();k++){
   int q=eq[k];U bm=0;for(int j=0;j<(int)nulls.size();j++)if(nulls[j]>>k&1)bm|=1ULL<<j;if(!bm)continue;
   auto addlin=[&](U x){while(x){int i=__builtin_ctzll(x);x&=x-1;lin[i]^=bm;}};
   auto mul=[&](U x,U y){
    addlin(x&y);
    while(x){int i=__builtin_ctzll(x);x&=x-1;for(U z=y;z;z&=z-1){int j=__builtin_ctzll(z);if(i!=j)Q[min(i,j)][max(i,j)]^=bm;}}
   };
   vector<int> odd;
   // S = C - 2 L + 4 Qpair; for C=16 or17 RHS = bit1(L) xor Qpair.
   for(int a:S){if(n[a^q]&2)addlin(coeff[a]);if(n[a^q]&1)odd.push_back(a);}
   for(int i=0;i<(int)odd.size();i++)for(int j=0;j<i;j++)mul(coeff[odd[i]],coeff[odd[j]]);
   for(auto [a,b]:pairs[q])mul(coeff[a],coeff[b]);
  }
  int l=d/2,h=d-l,L=1<<l,H=1<<h;vector<U> vl(L),vh(H),cl(L),ch(H);
  auto build=[&](int offset,int bits,vector<U>&vals,vector<U>&cs){for(int x=1;x<(1<<bits);x++){int i=__builtin_ctz(x),y=x&(x-1);U z=vals[y]^lin[offset+i];for(int b=y;b;b&=b-1)z^=Q[offset+i][offset+__builtin_ctz(b)];vals[x]=z;cs[x]=cs[y]^diff[offset+i];}};
  build(0,l,vl,cl);build(l,h,vh,ch);int a=h/2,b=h-a;vector<U> t1(1<<a),t2(1<<b);lo=50+2*(14-C[0]);hi=50+2*(C[0]-16);trials=ccount=0;
  for(int x=0;x<L;x++){
   U deriv[64]={};for(int i=0;i<l;i++)if(x>>i&1)for(int j=0;j<h;j++)deriv[j]^=Q[i][l+j];
   for(int i=1;i<(1<<a);i++)t1[i]=t1[i&(i-1)]^deriv[__builtin_ctz(i)];
   for(int i=1;i<(1<<b);i++)t2[i]=t2[i&(i-1)]^deriv[a+__builtin_ctz(i)];
   for(int y=0;y<H;y++)if((vl[x]^vh[y]^t1[y&((1<<a)-1)]^t2[y>>a])==0)test(cl[x]^ch[y]);
  }
  for(auto &v:valid){cout<<"LIFT";for(int a:v)cout<<" "<<a;cout<<'\n';}
  cout<<"profile "<<id++<<" parity "<<ccount<<" raw_options "<<trials<<" valid "<<valid.size()<<endl;
 }
}
