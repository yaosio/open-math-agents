#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){int fixed=atoi(argv[1]),mass=(50-fixed)/3,maxline=mass-9,maxm=(5*maxline-mass)/4;
 auto rot=[](int x){int y=0;for(int i=0;i<3;i++){int k=x>>(2*i)&3;y|=(k==0?0:k==1?2:k==2?3:1)<<(2*i);}return y;};
 vector<int> P;int id[64]={};for(int i=1;i<64;i++){int j=rot(i),k=rot(j);if(i==min({i,j,k})){id[i]=id[j]=id[k]=P.size();P.push_back(i);}}
 int n=P.size();assert(n==21);set<int> ls;int mask[21][21]={};
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int q=P[j],m=(1<<i)|(1<<j);for(int k=0;k<3;k++){m|=1<<id[P[i]^q];q=rot(q);}assert(__builtin_popcount((unsigned)m)==5);mask[i][j]=m;ls.insert(m);}
 vector<int> L(ls.begin(),ls.end()),line[21];for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(L[j]>>i&1)line[i].push_back(j);
 int load[21]={},x[21]={},ord[21];iota(ord,ord+21,0);
 // e1=1, e2=4 fixed max-weight points.
 int a=id[1],b=id[4];swap(ord[0],ord[a]);int at=find(ord,ord+21,b)-ord;swap(ord[1],ord[at]);
 unsigned long long nodes=0,full=0,pass=0,tally[21][21]={};
 for(auto [wa,wb]:vector<pair<int,int>>{{2,2},{2,1},{1,1}}){
  if(wa>maxm)continue;int maxw=wa;for(int j=0;j<21;j++)load[j]=0;x[a]=wa;x[b]=wb;for(int i:{a,b})for(int l:line[i])load[l]+=x[i];
  unsigned long long n0=nodes,f0=full,p0=pass;
  function<void(int,int,int,int)> rec=[&](int pos,int mass,int pairs,int nr3){
   nodes++;
   if(mass<0||mass>(21-pos)*maxw || pairs+mass*(maxw-1)/2<max(0,15-fixed*(fixed-1)/2))return; // upper bound for pairs
   if(pos==21){
    if(mass||pairs<max(0,15-fixed*(fixed-1)/2))return;
    
    full++;
    int cap[21];for(int i=0;i<21;i++)cap[i]=fixed*x[i]+x[i]*(x[i]-1)/2+(x[i]>0);
    for(int i=0;i<21;i++)if(x[i])for(int j=i+1;j<21;j++)if(x[j]){
     unsigned m=mask[i][j]&~((1<<i)|(1<<j));while(m){int k=__builtin_ctz(m);m&=m-1;cap[k]+=x[i]*x[j];}
    }
    if(*min_element(cap,cap+21)<16)return;
    pass++;int c2=count(x,x+21,2),c3=count(x,x+21,3);tally[c2][c3]++;
    // Collect labeled profile; all labels recoverable from P listing.
    for(int i=0;i<21;i++)cout<<x[i];cout<<'\n';return;
   }
   int i=ord[pos],mx=min(mass,wb);
   for(int l:line[i])mx=min(mx,maxline-load[l]);
   for(int w=0;w<=mx;w++){x[i]=w;for(int l:line[i])load[l]+=w;rec(pos+1,mass-w,pairs+w*(w-1)/2,nr3+(w==3));for(int l:line[i])load[l]-=w;}
   x[i]=0;
  };
  rec(2,mass-wa-wb,wa*(wa-1)/2+wb*(wb-1)/2,(wa==3)+(wb==3));
  cerr<<"case "<<wa<<wb<<" nodes "<<nodes-n0<<" full "<<full-f0<<" pass "<<pass-p0<<endl;
 }
 for(int c2=0;c2<21;c2++)for(int c3=0;c3<21;c3++)if(tally[c2][c3])cerr<<"counts "<<c2<<" "<<c3<<" "<<tally[c2][c3]<<endl;
}
