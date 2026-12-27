#include<bits/stdc++.h>
using namespace std;int check(const vector<int>&p){
 int m=p.size(),k=__builtin_ctz((unsigned)m);int sum=0;for(int a:p){if(a<0)return 0;sum+=a*a;}
 if(2*sum-25<(1<<(10-k))-1)return 0;
 for(int q=1;q<m;q++){int z=0;for(int a=0;a<m;a++)z+=p[a]*p[a^q];if(z< (1<<(9-k)))return 0;}
 return 1;
}
int main(){
 vector<vector<int>> cur={{25}};int vals[]={-7,-3,1,5};for(int k=1;k<=4;k++){
  int m=1<<(k-1);vector<vector<int>>out;long long tested=0;int w[8]={};
  for(auto &h:cur){function<void(int)>rec=[&](int pos){if(pos<m){for(int a:vals){w[pos]=a;rec(pos+1);}return;}tested++;int g[8];copy(w,w+m,g);for(int s=1;s<m;s*=2)for(int j=0;j<m;j+=2*s)for(int i=j;i<j+s;i++){int a=g[i],b=g[i+s];g[i]=a+b;g[i+s]=a-b;}
   vector<int>p(2*m);for(int i=0;i<m;i++){if(g[i]%m)return;int x=g[i]/m;if(abs(x)>h[i]||((h[i]+x)&1))return;p[i]=(h[i]+x)/2;p[i+m]=(h[i]-x)/2;}
   if(check(p))out.push_back(move(p));
  };rec(0);}
  cerr<<"k "<<k<<" parent "<<cur.size()<<" tested "<<tested<<" pass "<<out.size()<<endl;
  cur=move(out);
 }
 long long prof=0,marked=0;map<int,int> hist;
 for(auto&p:cur){int sq=0,occ=0;for(int a:p){sq+=a*a;occ+=a>0;}bool ok=false;for(int i=0;i<16;i++)if(sq+p[i]*p[i]-25+occ-(p[i]>0)>=63){marked++;ok=true;hist[2*p[i]]++;cout<<"PROFILE "<<i;for(int x:p)cout<<" "<<x;cout<<'\n';}prof+=ok;}
 cerr<<"profiles "<<prof<<" marked "<<marked<<" fixed hist";for(auto [a,b]:hist)cerr<<" "<<a<<":"<<b;cerr<<endl;
}
