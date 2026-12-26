#include<bits/stdc++.h>
using namespace std;
int low(int x){return min(x,x^15);}
vector<array<int,4>> perms;
int canon(int t,int k){
 int best=INT_MAX;
 for(auto p:perms){int o=0;for(int i=0;i<k;i++){int x=t>>(3*i)&7,v=0;for(int j=0;j<4;j++)if(x>>j&1)v|=1<<p[j];o|=low(v)<<(3*i);}best=min(best,o);}return best;
}
int main(int argc,char**argv){
 int k=argc>1?atoi(argv[1]):3;int r=11-k,N=1<<r;
 array<int,4> p={0,1,2,3};do{if((p[0]^p[3])==3)perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
 vector<int> types,ind(1<<(3*k),-1),par,rawcanon(1<<(3*k));for(int t=0;t<(1<<(3*k));t++){rawcanon[t]=canon(t,k);if(rawcanon[t]==t){ind[t]=types.size();types.push_back(t);int a=0;for(int i=0;i<k;i++)a|=__builtin_parity(t>>(3*i)&7)<<i;par.push_back(a);}}
 int L=types.size();cout<<"local types "<<L<<flush<<endl;
 vector<vector<int>> maps;vector<int> basis;function<void(int)> build=[&](int s){
  if((int)basis.size()==k){vector<int> m;for(int t:types){int q=0;for(int i=0;i<k;i++){int v=0;for(int j=0;j<k;j++)if(basis[i]>>j&1)v^=t>>(3*j)&7;q|=v<<(3*i);}m.push_back(ind[rawcanon[q]]);}maps.push_back(move(m));return;}
  for(int x=1;x<(1<<k);x++)if(!(s>>x&1)){basis.push_back(x);int v=s;for(int j=0;j<(1<<k);j++)if(s>>j&1)v|=1<<(j^x);build(v);basis.pop_back();}
 };build(1);
 cout<<"GL "<<maps.size()<<flush<<endl;
 long long count=0,shapes=0,forced=0,rejected=0,live=0;
 ofstream out("radius2/agent-signed-fourplanes-r"+to_string(r)+".txt");
 auto process=[&](array<int,4> t){
  count++;
  for(auto&m:maps){array<int,4> z;for(int i=0;i<4;i++)z[i]=m[t[i]];sort(z.begin(),z.end());if(z<t)return;}
  int rows[8]={15,240,3840,61440};for(int j=0;j<k;j++)for(int i=0;i<4;i++)rows[4+j]|=(types[t[i]]>>(3*j)&7)<<(4*i);
  vector<int> rel{0};for(int i=0;i<4+k;i++){int n=rel.size();if(find(rel.begin(),rel.end(),rows[i])!=rel.end())return;for(int j=0;j<n;j++){int v=rel[j]^rows[i];if(__builtin_popcount((unsigned)v)==2)return;rel.push_back(v);}}
  shapes++;
  // Basis of orthogonal complement mod ones. Use linear algebra pivot.
  vector<int> ev{65535}; int piv[16]={};piv[15]=65535;
  for(int e=1;e<65536&&int(ev.size())<r+1;e++){
   bool ok=true;for(int i=0;i<4+k;i++)if(__builtin_parity(e&rows[i])){ok=false;break;}if(!ok)continue;
   int x=e;for(int i=15;i>=0&&x;i--)if(x>>i&1){if(piv[i])x^=piv[i];else{piv[i]=x;ev.push_back(e);break;}}
  }
  assert((int)ev.size()==r+1);vector<int>B(16);for(int i=0;i<16;i++)for(int j=1;j<=r;j++)B[i]|=(ev[j]>>i&1)<<(j-1);
  set<int> F,diag;for(int i=0;i<16;i+=4){F.insert(B[i]^B[i+1]);F.insert(B[i]^B[i+2]);diag.insert(B[i]^B[i+3]);}
  for(int d:diag)if(F.count(d))return;
  for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)if(i/4!=j/4&&F.count(B[i]^B[j]))return;
  vector<int> cb(N),ct(N);for(int b:B)cb[b]=1;
  for(int f:F)for(int b:B)if(++ct[b^f]>1&&!cb[b^f])return;
  for(int b:B)if(ct[b]!=2)return;
  forced++;
  vector<int> can,hits(N);for(int x=1;x<N;x++){
   bool ok=true;for(int b:B)if(ct[x^b]){ok=false;break;}if(ok){can.push_back(x);for(int b:B)hits[x^b]=1;}
  }
  for(int x=0;x<N;x++)if(!ct[x]&&!hits[x]){rejected++;return;}
  if(can.size()<(size_t)(N/16+1-F.size())){rejected++;return;}
  live++;out<<B.size()<<" "<<F.size()<<" "<<can.size()<<"\n";for(int x:B)out<<x<<" ";out<<"\n";for(int x:F)out<<x<<" ";out<<"\n";for(int x:can)out<<x<<" ";out<<"\n";out.flush();
 };
 auto canonical=[&](const vector<int>&t){array<int,4> z;int n=t.size();for(auto&m:maps){for(int i=0;i<n;i++)z[i]=m[t[i]];sort(z.begin(),z.begin()+n);if(lexicographical_compare(z.begin(),z.begin()+n,t.begin(),t.end()))return false;}return true;};
 long long prefixes[4]={0};
 vector<int>T;
 function<void(int)> pref=[&](int lower){
   if(T.size()==3){int need=par[T[0]]^par[T[1]]^par[T[2]];for(int d=lower;d<L;d++)if(par[d]==need)process({T[0],T[1],T[2],d});return;}
   for(int t=lower;t<L;t++){T.push_back(t);if(canonical(T)){prefixes[T.size()]++;pref(t);}T.pop_back();}
 };
 pref(0);
 cout<<"prefixes "<<prefixes[1]<<" "<<prefixes[2]<<" "<<prefixes[3]<<endl;
 cout<<"parity candidates "<<count<<" shapes "<<shapes<<" forced "<<forced<<" rejects "<<rejected<<" live "<<live<<endl;
}
