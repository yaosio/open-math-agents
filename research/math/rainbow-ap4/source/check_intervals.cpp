#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
bool prime(int p){for(int d=2;d*d<=p;++d)if(p%d==0)return false;return p>1;}
int main(){
 long long cases=0;int smallestMargin=1000000, last=0;
 for(int p=5;p<481;p+=2)if(prime(p)){
   int q=p/4;
   for(int a=q;a<=q+1;++a)for(int b=q;b<=q+1;++b){
     if(p-a-b<2*q || p-a-b>2*q+2)continue;
     int hmax=p-a-b;
     for(int g=0;2*g<=hmax;++g){
       int L=a+b+g;
       vector<unsigned char> cls(p,2);
       for(int x=0;x<a;++x)cls[x]=0;
       for(int x=a+g;x<L;++x)cls[x]=1;
       vector<int> root(p), sz(p,1);
       iota(root.begin(),root.end(),0);
       auto find=[&](int x){while(x!=root[x]){root[x]=root[root[x]];x=root[x];}return x;};
       int best=1;
       for(int d=1;2*d<p;++d){
         for(int t=0;t<p;++t){
           int u=t+d;if(u>=p)u-=p;
           int v=u+d;if(v>=p)v-=p;
           int w=v+d;if(w>=p)w-=p;
           array<int,4> x={t,u,v,w};
           int na=0, nb=0, ne=0,e1=-1,e2=-1;
           for(int z:x)if(cls[z]==0)++na;else if(cls[z]==1)++nb;else {if(ne==0)e1=z;else if(ne==1)e2=z;++ne;}
           if(na==1 && nb==1 && ne==2){
             int i=find(e1),j=find(e2);
             if(i!=j){if(sz[i]<sz[j])swap(i,j);sz[i]+=sz[j];root[j]=i;best=max(best,sz[i]);}
           }
         }
       }
       ++cases; smallestMargin=min(smallestMargin,best-(q+1));
       // For p mod 4 = 1, there is only one larger color, potentially assigned already.
       int max_remaining=(p-a-b==2*q)?q:q+1;
       if(best<=max_remaining){printf("FAIL p=%d a=%d b=%d g=%d max=%d best=%d\n",p,a,b,g,max_remaining,best);return 1;}
     }
   }last=p;
 }
 printf("All %lld cases through p=%d have an oversized connected component; min margin over q+1 is %d.\n",cases,last,smallestMargin);
}
