#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
U mv(U x,const array<int,16>&p){U y=0;for(int i=0;i<16;i++)y|=((x>>(4*i))&15ULL)<<(4*p[i]);return y;}
int main(){unordered_set<U>S;string tag;long long tot=0,reject=0;
 while(cin>>tag){int mark;cin>>mark;int p[16],sq=0,occ=0;for(int&i:p){cin>>i;sq+=i*i;occ+=i>0;}int a=2*p[mark],slack=sq+p[mark]*p[mark]-25+occ-(a>0)-63;tot++;
  if(slack<3*max(0,a-9)){reject++;continue;}U v=0;for(int i=0;i<16;i++)v|=U(p[i^mark])<<(4*i);S.insert(v);}
 vector<array<int,16>> G(3);for(int i=0;i<16;i++){G[0][i]=(i&12)|((i&1)<<1)|((i&2)>>1);G[1][i]=((i<<1)&15)|(i>>3);G[2][i]=i^((i>>1)&1);}
 cerr<<"input "<<tot<<" sidon rejects "<<reject<<" unique "<<S.size()<<endl;
 int id=0;map<int,int> hist;
 while(!S.empty()){
  U v=*S.begin();vector<U> q={v};S.erase(v);long long seen=1;U best=v;
  for(size_t i=0;i<q.size();i++)for(auto&p:G){U u=mv(q[i],p);if(S.erase(u)){q.push_back(u);best=min(best,u);}}
  hist[2*(best&15)]++;cout<<"PROFILE "<<id++<<" ";for(int i=0;i<16;i++)cout<<((best>>(4*i))&15)<<" ";cout<<'\n';
 }
 cerr<<"classes "<<id<<" fixed hist";for(auto[a,n]:hist)cerr<<" "<<a<<":"<<n;cerr<<endl;
}
