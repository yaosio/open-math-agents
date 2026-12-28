#include<bits/stdc++.h>
using namespace std;
int T,m,D,C,td,rk;vector<int>lab,raw,lo,hi,bad;uint64_t pairs=0,dual_ct=0,distinct_ct=0,cubic_ct=0,parse_ct=0,overlap_ct=0;vector<vector<int>>surv;
inline int dot(int a,int b){return __builtin_parity(a&b);}
bool add_eq(int v,int b,int *p,int *q){while(v){int k=31-__builtin_clz(v);if(!p[k]){p[k]=v;q[k]=b;return true;}v^=p[k];b^=q[k];}return b==0;}
int complete(int x,int*p,int*q,bool affine){for(int k=0;k<m;k++)if(p[k]&&(dot(p[k],x)!=(affine?q[k]:0)))x^=1<<k;return x;}
vector<int> nullspace(vector<int>rows){int p[16]={},q[16]={};for(int v:rows)assert(add_eq(v,0,p,q));vector<int>B;for(int j=0;j<m;j++)if(!p[j])B.push_back(complete(1<<j,p,q,false));return B;}
void inspect(vector<int>rows){
 dual_ct++;auto B=nullspace(rows);assert(B.size()==8);vector<int>v(T);for(int j=0;j<T;j++){int a=lab[j]<<8;for(int k=0;k<8;k++)if(raw[B[k]]>>j&1)a|=1<<k;v[j]=a;}
 auto tmp=v;sort(tmp.begin(),tmp.end());if(tmp[0]==0||adjacent_find(tmp.begin(),tmp.end())!=tmp.end())return;distinct_ct++;
 int pairW=0,tri=0;for(int i=0;i<T;i++)for(int j=i+1;j<T;j++){int z=v[i]^v[j];pairW+=(z>>8)==1;for(int k=j+1;k<T;k++)tri+=z==v[k];}
 int req=47616-144*256-2304*T,base=3072*tri-384*pairW+24*td*(256-8*C);
 if(base>req)return;cubic_ct++;
 vector<int>vals{0};for(int b:B){size_t s=vals.size();for(size_t i=0;i<s;i++)vals.push_back(vals[i]^b);}assert(vals.size()==256);
 int minsum=C*C,maxsum=C*C;long long minweighted=1LL*C*C*td;int caps[7]={};
 for(int h=1;h<256;h++){int u=vals[h];assert(lo[u]>=0);minsum+=lo[u];maxsum+=hi[u];int w=td-2*__builtin_popcount(raw[u]&((1<<td)-1));minweighted+=1LL*w*lo[u];caps[w+td]+=hi[u]-lo[u];}
 int target=256*C;if(target<minsum||target>maxsum)return;parse_ct++;
 int rem=target-minsum;for(int j=0;j<=2*td;j++){int take=min(rem,caps[j]);minweighted+=1LL*(j-td)*take;rem-=take;}assert(!rem);
 // C autocorrelation sum = weighted squared Fourier /256, nonnegative.
 // Exact lower bound; ceil division because integer overlap counts.
 int ov=max(0LL,(minweighted+255)/256);
 if(base+384*ov>req)return;overlap_ct++;
 if(surv.size()<20)surv.push_back(v);
}
void last(int r1,int r2){
 int p[16]={},q[16]={};int cnt=0;
 for(int u:bad)if(!dot(r1,u)&&(!r2||!dot(r2,u))){
  if(!add_eq(u,1,p,q))return;cnt++;
 }
 int x=complete(0,p,q,true);vector<int>v{x};for(int j=0;j<m;j++)if(!p[j]){int b=complete(1<<j,p,q,false);int n=v.size();for(int i=0;i<n;i++)v.push_back(v[i]^b);}
 for(int r:v){
  if(r2){if(r<=r2||(r^r1)<r||(r^r2)<r||(r^r1^r2)<r)continue;inspect({r1,r2,r});}
  else {if(r<=r1||(r^r1)<r)continue;inspect({r1,r});}
 }
}
int main(int argc,char**argv){ifstream f(argv[1]);f>>T>>m;D=1<<m;td=T-12;C=108-2*T;rk=m-8;lab.resize(T);for(int&x:lab)f>>x;raw.resize(D);lo.resize(D);hi.resize(D);for(int u=0;u<D;u++){f>>raw[u]>>lo[u]>>hi[u];if(u&&lo[u]<0)bad.push_back(u);}
 for(int a=1;a<D;a++){if(rk==2){last(a,0);continue;}assert(rk==3);for(int b=a+1;b<D;b++){if((a^b)<b)continue;pairs++;last(a,b);}}
 cout<<argv[1]<<" m="<<m<<" bad="<<bad.size()<<" pairs="<<pairs<<" subspaces="<<dual_ct<<" distinct="<<distinct_ct<<" cubic="<<cubic_ct<<" parseval="<<parse_ct<<" overlap="<<overlap_ct<<endl;
 for(auto&v:surv){for(int x:v)cout<<x<<" ";cout<<endl;}
}
