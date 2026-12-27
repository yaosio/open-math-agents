#include<bits/stdc++.h>
using namespace std;
int A[51],P[51],cnt[256],decv[256],mapq[1024];
struct Cand{int score,a,b,del,tight;array<int,50>V;bool operator<(const Cand&o)const{return tie(score,tight,a,b,del)<tie(o.score,o.tight,o.a,o.b,o.del);}};
int main(){
 for(int&x:A)cin>>x;priority_queue<Cand>Q;int best=1e9;long long kernels=0,profiles=0;
 // each 2-space has three nonzero elements; choose two smallest.
 for(int a=1;a<1024;a++)for(int b=a+1;b<1024;b++){
  if((a^b)<b)continue;kernels++;
  int s=a,t=b,i=__builtin_ctz((unsigned)s);if(t>>i&1)t^=s;int j=__builtin_ctz((unsigned)t);
  auto f=[&](int x){if(x>>i&1)x^=s;if(x>>j&1)x^=t;int y=0,k=0;for(int v=0;v<10;v++)if(v!=i&&v!=j)y|=((x>>v)&1)<<k++;return y;};
  for(int k=0;k<51;k++)P[k]=f(A[k]);fill(cnt,cnt+256,0);for(int k=0;k<51;k++)for(int l=0;l<k;l++)cnt[P[k]^P[l]]++;
  int origTight=0;for(int d=0;d<256;d++)origTight+=cnt[d]==4-(d==0);
  for(int k=0;k<51;k++){
   int touch[50],n=0;for(int l=0;l<51;l++)if(l!=k){int d=P[k]^P[l];if(!decv[d]++)touch[n++]=d;}
   int score=0,tight=origTight;for(int l=0;l<n;l++){int d=touch[l],old=cnt[d],v=old-decv[d],need=4-(d==0);score+=max(0,need-v);tight+=(v==need)-(old==need);decv[d]=0;}
   profiles++;
   if(score>best+2)continue;
   if(score<best){best=score;cerr<<"best "<<best<<" kernel "<<a<<","<<b<<" delete "<<k<<"\n";}
   if(Q.size()<2000||tie(score,tight)<tie(Q.top().score,Q.top().tight)){
    Cand z;z.score=score;z.tight=tight;z.a=a;z.b=b;z.del=k;int m=0;for(int l=0;l<51;l++)if(k!=l)z.V[m++]=P[l];
    Q.push(z);if(Q.size()>2000)Q.pop();
   }
  }
 }
 vector<Cand>R;while(!Q.empty()){R.push_back(Q.top());Q.pop();}reverse(R.begin(),R.end());int id=0;
 for(auto&z:R){cout<<"KEEP "<<id++<<" score "<<z.score<<" tight "<<z.tight<<" kernel "<<z.a<<","<<z.b<<" del "<<z.del<<" ";for(int x:z.V)cout<<x<<",";cout<<"\n";}
 cerr<<"kernels "<<kernels<<" profiles "<<profiles<<" best "<<best<<"\n";
}
