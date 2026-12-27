#include<bits/stdc++.h>
using namespace std;using B=bitset<1024>;int R[1024],g[1024],W[1024],r[1024],q[64],xs[64],V[64][64];
vector<pair<int,int>>pool;vector<B>mask;map<pair<int,int>,int>ids;B orth[1024];long long cnt=0,illegal=0,mass=0,old=0,fresh=0,live=0,tests=0;
int M;B covered;vector<int>cs;
int getid(int a,int b){if(a>b)swap(a,b);if(b>(a^b))b=a^b;auto p=make_pair(a,b);auto it=ids.find(p);if(it!=ids.end())return it->second;int i=pool.size();ids[p]=i;pool.push_back(p);mask.push_back(orth[a]&orth[b]);return i;}
bool test(int i){auto[a,b]=pool[i];int c=a^b; if(W[a]%3||W[b]%3||W[c]%3)return false;if((mask[i]&~covered).none())return false;tests++;
 int x=(-6-W[a])/3,y=(-6-W[b])/3,z=(-6-W[c])/3;int h[4]={M+x+y+z,M-x+y-z,M+x-y-z,M-x-y+z};
 for(int v:h)if(v<0||(v%4)){covered|=mask[i];cs.push_back(i);return covered.all();}return false;
}
void output(int id,int subset){cout<<"PROOF "<<id<<" "<<subset<<" "<<cs.size();for(int i:cs)cout<<" "<<pool[i].first<<" "<<pool[i].second;cout<<"\n";}
int main(){for(int i=0;i<1024;i++)cin>>R[i];for(int i=0;i<1024;i++)cin>>g[i];for(int u=0;u<1024;u++)for(int c=0;c<1024;c++)if(!__builtin_parity(u&c))orth[u].set(c);
 int n;cin>>n;vector<int>seedplanes;for(int i=0,a,b;i<n;i++){cin>>a>>b;seedplanes.push_back(getid(a,b));}cin>>n;for(int i=0,a,b;i<n;i++){cin>>a>>b;getid(a,b);}cerr<<"initial planes "<<pool.size()<<endl;
 int id=0,flats=0;long long robust=0;while(cin>>id>>n){for(int &x:q)cin>>x;for(int i=0;i<n;i++)cin>>xs[i];
  for(int i=0;i<n;i++)for(int j=0;j<64;j++)V[i][j]=-g[xs[i]]*(1-2*__builtin_parity(xs[i]&q[j]));
  B basecovered;vector<pair<int,int>>clauses;int mode[1024];fill(mode,mode+1024,-1);
  vector<int>H={0},basis;for(int d:q){d^=q[0];if(find(H.begin(),H.end(),d)!=H.end())continue;int m=H.size();for(int i=0;i<m;i++)H.push_back(H[i]^d);basis.push_back(d);}
  vector<int>K;for(int u=0;u<1024;u++){bool ok=true;for(int h:basis)if(__builtin_parity(u&h)){ok=false;break;}if(ok)K.push_back(u);}for(int i=0;i<n;i++)for(int u:K)mode[xs[i]^u]=i;
  for(int j:seedplanes){auto[a,b]=pool[j];int cell[4]={};for(int x=0;x<1024;x++)cell[__builtin_parity(a&x)+2*__builtin_parity(b&x)]+=R[x];for(int x:q)cell[__builtin_parity(a&x)+2*__builtin_parity(b&x)]-=R[x];bool bad=false;for(int h=0;h<4;h++)if(cell[h]>(h?52:46))bad=true;if(!bad)continue;int m=0;for(int u:{a,b,a^b})if(mode[u]>=0)m|=1<<mode[u];if(!m)basecovered|=mask[j];else clauses.push_back({m,j});}
  for(int sub=1;sub<(1<<n);sub++){cnt++;B pre=basecovered;for(auto [m,j]:clauses)if(!(m&sub))pre|=mask[j];if(pre.all()){robust++;continue;}copy(R,R+1024,r);int mm=0;
   for(int j=0;j<64;j++){int v=r[q[j]];for(int i=0;i<n;i++)if(sub>>i&1)v+=V[i][j];r[q[j]]=(v%3+3)%3;}
   if(r[0]){illegal++;continue;}
   for(int v:r)mm+=v;assert((202-mm)%3==0);M=(202-mm)/3;if(M<0){mass++;continue;}
   copy(r,r+1024,W);for(int k=1;k<1024;k*=2)for(int i=0;i<1024;i+=2*k)for(int j=i;j<i+k;j++){int a=W[j],b=W[j+k];W[j]=a+b;W[j+k]=a-b;}
   assert(W[0]%3==1);for(int j=1;j<1024;j++)assert((W[j]%3+3)%3!=1);
   covered.reset();cs.clear();bool ok=false;
   for(int i=0;i<(int)pool.size();i++)if(test(i)){ok=true;break;}
   if(ok){old++;output(id,sub);continue;}
   vector<int>F;for(int j=1;j<1024;j++)if(W[j]%3==0)F.push_back(j);
   for(int a:F){for(int b:F){if(a>=b||(a^b)<b||W[a^b]%3)continue;int i=getid(a,b);if(test(i)){ok=true;break;}}if(ok)break;}
   if(ok){fresh++;output(id,sub);}else{live++;cout<<"LIVE "<<id<<" "<<sub<<" "<<1024-covered.count();for(int c=0;c<1024;c++)if(!covered[c])cout<<" "<<c;cout<<"\n";}
  }
  flats++;if(flats%100==0)cerr<<"flats "<<flats<<" candidates "<<cnt<<" ill "<<illegal<<" mass "<<mass<<" old "<<old<<" fresh "<<fresh<<" live "<<live<<" pool "<<pool.size()<<" robust "<<robust<<" tests "<<tests<<endl;
 }
 cerr<<"DONE flats "<<flats<<" candidates "<<cnt<<" ill "<<illegal<<" mass "<<mass<<" old "<<old<<" fresh "<<fresh<<" live "<<live<<" pool "<<pool.size()<<" robust "<<robust<<" tests "<<tests<<endl;
}
