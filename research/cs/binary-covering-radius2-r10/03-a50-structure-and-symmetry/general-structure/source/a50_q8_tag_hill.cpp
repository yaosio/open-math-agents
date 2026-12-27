#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int P[50],C[256],W[256],pop[256];mt19937_64 rng(20261227);
vector<U>edge[256];U rows[50],charneg[256],basis[50];int freev[50],nf;
int pc(U x){return __builtin_popcountll(x);}
bool insertrow(U r){U z=r&((1ULL<<50)-1);while(z){int k=63-__builtin_clzll(z);if(rows[k])r^=rows[k],z=r&((1ULL<<50)-1);else{rows[k]=r;return true;}}return !(r>>50);}
U complete(U b){for(int i=0;i<50;i++)if(rows[i]&&((pc(rows[i]&b)&1)!=int(rows[i]>>50&1)))b^=1ULL<<i;return b;}

// 64 simultaneous candidate tag vectors. Each column bitmask says
// which candidates set the tag of that vertex; pair XOR gives 64 answers.
pair<int,U> batch(const vector<U>&L){
 int best=9999;U bb=0;
 for(int start=0;start<(int)L.size();start+=64){
  int n=min(64,(int)L.size()-start);U v[50]={},count[11]={},active=n==64?~0ULL:((1ULL<<n)-1);
  for(int j=0;j<n;j++)for(U x=L[start+j];x;x&=x-1)v[__builtin_ctzll(x)]|=1ULL<<j;
  auto bump=[&](U m){m&=active;for(int k=0;m;k++){U next=count[k]&m;count[k]^=m;m=next;}};
  for(int d=0;d<256;d++){U one=0,zero=0,two=0,ztwo=0;for(U e:edge[d]){int i=__builtin_ctzll(e);int j=63-__builtin_clzll(e);U a=v[i]^v[j];two|=one&a;one|=a;ztwo|=zero&~a;zero|=~a;}
   bump(~one);bump(~two);bump(~zero);if(d)bump(~ztwo);
  }
  for(int j=0;j<n;j++){int c=0;for(int k=0;k<11;k++)c|=int(count[k]>>j&1)<<k;if(c<best){best=c;bb=L[start+j];}}
 }
 return {best,bb};
}

int main(int argc,char**argv){int trials=atoi(argv[1]),steps=atoi(argv[2]),id=0,global=999;
 while(cin>>P[0]){for(int i=1;i<50;i++)cin>>P[i];for(int d=0;d<256;d++)edge[d].clear();fill(rows,rows+50,0);for(int i=0;i<50;i++)for(int j=0;j<i;j++)edge[P[i]^P[j]].push_back((1ULL<<i)|(1ULL<<j));
 for(int d=0;d<256;d++)if(edge[d].size()==4-(d==0)){U r=0;for(U e:edge[d])r^=e;assert(insertrow(r));}
 insertrow(1);bool span[256]={};span[0]=true;for(int i=1;i<50;i++){int p=P[i]^P[0];if(!span[p]){bool T[256];copy(span,span+256,T);for(int x=0;x<256;x++)if(T[x])span[x^p]=true;assert(insertrow(1ULL<<i));}}
 vector<U>delta;for(int i=0;i<50;i++)if(rows[i]){U x=0;for(int j=0;j<50;j++)if(rows[j]&&((pc(rows[j]&x)&1)!=(i==j)))x^=1ULL<<j;delta.push_back(x);}else delta.push_back(complete(1ULL<<i));
 for(int i=0;i<50;i++)delta.push_back(1ULL<<i);
 U bestbits=0;int best=999;
 for(int trial=0;trial<trials;trial++){U b=rng()&((1ULL<<50)-1);int s=batch({b}).first,last=0;U bestB=b;int bs=s;int tabu[100]={};
 for(int t=0;t<steps;t++){if(s<best){best=s;bestbits=b;if(s<global){global=s;cerr<<"best "<<s<<" profile "<<id<<" trial "<<trial<<" step "<<t<<endl;}if(!s)break;}if(s<bs){bs=s;bestB=b;last=t;}
  vector<U>L;vector<int>E;for(int i=0;i<(int)delta.size();i++)if(tabu[i]<=t){L.push_back(b^delta[i]);E.push_back(i);}
  auto [v,c]=batch(L);int i=find(L.begin(),L.end(),c)-L.begin();tabu[E[i]]=t+3+rng()%6;s=v;b=c;
  if(t-last>50){b=bestB;for(int j=0;j<3;j++)b^=delta[rng()%delta.size()];s=batch({b}).first;last=t;fill(tabu,tabu+100,0);}
 }
 if(best==0)break;
 }
 cout<<"RESULT "<<id++<<" score "<<best<<" ";for(int i=0;i<50;i++)cout<<(P[i]|(int(bestbits>>i&1)<<8))<<",";cout<<endl;
 }
}
