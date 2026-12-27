#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
using F=array<int,8>;
F fun(int a,int b,int c){F f{};for(int x=0;x<8;x++)f[x]=(x&1?a:0)^(x&2?b:0)^(x&4?c:0);return f;}
bool inv(F f){int m=0;for(int x:f)m|=1<<x;return m==255;}
F compose(F a,F b){F f;for(int i=0;i<8;i++)f[i]=a[b[i]];return f;}F inverse(F a){F f;for(int i=0;i<8;i++)f[a[i]]=i;return f;}
F sum(F a,F b){F f;for(int i=0;i<8;i++)f[i]=a[i]^b[i];return f;}
U plane(F a){U p=0;for(int x=0;x<8;x++)p|=1ULL<<(x|(a[x]<<3));return p;}
int main(){vector<F>G,H;F I=fun(1,2,4);for(int a=1;a<8;a++)for(int b=1;b<8;b++)for(int c=1;c<8;c++){auto f=fun(a,b,c);if(inv(f)){G.push_back(f);if(inv(sum(f,I)))H.push_back(f);}}
 set<pair<F,F>>S;for(auto a:H)for(auto b:H)if(a<b&&inv(sum(a,b)))S.insert({a,b});int total=S.size();int cls=0;
 while(!S.empty()){auto [a,b]=*S.begin();set<pair<F,F>>O;for(auto g:G){auto x=compose(compose(g,a),inverse(g)),y=compose(compose(g,b),inverse(g));if(x>y)swap(x,y);O.insert({x,y});}for(auto p:O)S.erase(p);
 cout<<"CLASS "<<cls++<<" orbit "<<O.size()<<" ";for(auto f:{a,b})cout<<f[1]<<","<<f[2]<<","<<f[4]<<" ";cout<<endl;
 U P=plane(a),Q=plane(b);cout<<P<<" "<<Q<<"\n";
 }
 cerr<<"matrices "<<G.size()<<" candidates "<<H.size()<<" pairs "<<total<<" classes "<<cls<<endl;
}
