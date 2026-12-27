#include<bits/stdc++.h>
using namespace std;using B=bitset<1024>;using S=bitset<128>;int R[1024],g[1024];vector<int>RP;
struct P{int d,j,margin;B chars,cent;S one,two;};vector<P>cs;
int main(int argc,char**argv){ifstream pp(argv[1]);for(int i=0;i<1024;i++){cin>>R[i];if(R[i])RP.push_back(i);}for(int &x:g)cin>>x;assert(RP.size()<=128);
 int d,j,margin;while(pp>>d>>j>>margin){vector<int>b(d),K={0};for(int &x:b)pp>>x;for(int x:b){int n=K.size();for(int i=0;i<n;i++)K.push_back(K[i]^x);}P p;p.d=d;p.j=j;p.margin=margin;for(int u:K)if(u)p.chars.set(u);
 for(int x=0;x<1024;x++){bool ok=true;for(int u:b)if(__builtin_parity(u&x)){ok=false;break;}if(ok)p.cent.set(x);}
 int total=0;for(int i=0;i<(int)RP.size();i++){int x=RP[i],h=0;for(int k=0;k<d;k++)h|=__builtin_parity(x&b[k])<<k;if(h==j){total+=R[x];(R[x]==1?p.one:p.two).set(i);}}
 assert(total-(208/(1<<d)-(j==0?6:0))==margin);cs.push_back(p);
 }
 sort(cs.begin(),cs.end(),[](const P&a,const P&b){return make_pair(-a.margin,a.d)<make_pair(-b.margin,b.d);});cerr<<"certs "<<cs.size()<<endl;
 int id,n,M,lb,blocks,closed=0;long long tests=0;map<int,int>hist;while(cin>>id>>n>>M>>lb>>blocks){int K[8];for(int &x:K)cin>>x;vector<int>xs(n);for(int &x:xs)cin>>x;B avail,covered;for(int x:xs)for(int k:K)avail.set(x^(k&1023));S Q;
 for(int i=0;i<(int)RP.size();i++){int x=RP[i];bool ok=true;for(int k:K)if(__builtin_parity(x&(k&1023))!=(k>>10)){ok=false;break;}if(ok)Q.set(i);}
 for(auto&p:cs){if((p.cent&~covered).none()||(p.chars&avail).any())continue;tests++;int m=(p.one&Q).count()+2*(p.two&Q).count();if(m<p.margin){covered|=p.cent;if(covered.all())break;}}
 if(covered.all())closed++;else{hist[n]++;cout<<id<<" "<<n<<" "<<M<<" "<<covered.count();for(int k:K)cout<<" "<<k;for(int x:xs)cout<<" "<<x;cout<<"\n";}
 }
 cerr<<"deep robust closed "<<closed<<" tests "<<tests<<"\nlive ";for(auto[n,c]:hist)cerr<<n<<":"<<c<<" ";cerr<<endl;
}
