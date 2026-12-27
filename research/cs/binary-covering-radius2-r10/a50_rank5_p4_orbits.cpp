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
 using U=uint64_t;unordered_set<U>S;for(auto&p:cur){U z=0;for(int i=0;i<16;i++)z|=U(p[i])<<(4*i);S.insert(z);}
 vector<array<int,16>>G(3);for(int i=0;i<16;i++){G[0][i]=(i&12)|((i&1)<<1)|((i&2)>>1);G[1][i]=((i<<1)&15)|(i>>3);G[2][i]=i^((i>>1)&1);}
 int classes=0;long long total=0;while(!S.empty()){U v=*S.begin(),best=v;vector<U>q={v};S.erase(v);for(size_t i=0;i<q.size();i++)for(auto&p:G){U u=0;for(int j=0;j<16;j++)u|=((q[i]>>(4*j))&15)<<(4*p[j]);if(S.erase(u)){q.push_back(u);best=min(best,u);}}total+=q.size();classes++;cout<<"PROFILE";for(int j=0;j<16;j++)cout<<" "<<((best>>(4*j))&15);cout<<'\n';}
 cerr<<"total "<<total<<" classes "<<classes<<endl;
}
