#include<bits/stdc++.h>
using namespace std;using B=bitset<1024>;using S=bitset<128>;int R[1024],g[1024];vector<int>RP;
struct P{int margin;B chars,cent;S one,two;};vector<P>p2,pall;
int main(int argc,char**argv){ifstream pp(argv[1]),f1(argv[2]),f2(argv[3]);for(int i=0;i<1024;i++){cin>>R[i];if(R[i])RP.push_back(i);}for(int&x:g)cin>>x;int d,j,margin;
 while(pp>>d>>j>>margin){vector<int>b(d),K={0};for(int&x:b)pp>>x;for(int x:b){int n=K.size();for(int i=0;i<n;i++)K.push_back(K[i]^x);}sort(K.begin(),K.end());assert(adjacent_find(K.begin(),K.end())==K.end());P p;p.margin=margin;for(int u:K)if(u){assert(g[u]==1);p.chars.set(u);}for(int x=0;x<1024;x++){bool ok=true;for(int u:b)if(__builtin_parity(u&x)){ok=false;break;}if(ok)p.cent.set(x);}int m=0;for(int i=0;i<(int)RP.size();i++){int h=0;for(int k=0;k<d;k++)h|=__builtin_parity(RP[i]&b[k])<<k;if(h==j){m+=R[RP[i]];(R[RP[i]]==1?p.one:p.two).set(i);}}assert(m-(208/(1<<d)-(j==0?6:0))==margin);if(d==2)p2.push_back(p);pall.push_back(p);}
 // Read expected survivors and exact mode lists before direct audit.
 map<int,vector<int>>e1,e2;string line;
 while(getline(f1,line)){istringstream s(line);int id,n,cv,k;s>>id>>n>>cv;for(int i=0;i<8;i++)s>>k;vector<int>v(n);for(int&x:v)s>>x;e1[id]=move(v);}
 while(getline(f2,line)){istringstream s(line);int id,n,M,cv,k;s>>id>>n>>M>>cv;for(int i=0;i<8;i++)s>>k;vector<int>v(n);for(int&x:v)s>>x;e2[id]=move(v);}
 sort(pall.begin(),pall.end(),[](auto&a,auto&b){return a.margin>b.margin;});
 int w,id=0,c1=0,c2=0;while(cin>>w){int K[8];for(int&x:K)cin>>x;vector<int>Q;for(int x=0;x<1024;x++){bool ok=true;for(int u:K)if(__builtin_parity(x&(u&1023))!=(u>>10)){ok=false;break;}if(ok)Q.push_back(x);}assert(Q.size()==128);
 // Independent direct mode test: calculate annihilator from Q's differences, not given K.
 vector<int>H={0},basis;for(int x:Q){x^=Q[0];if(find(H.begin(),H.end(),x)!=H.end())continue;int n=H.size();for(int i=0;i<n;i++)H.push_back(H[i]^x);basis.push_back(x);}assert(H.size()==128);
 vector<int>ann;for(int u=0;u<1024;u++){bool ok=true;for(int x:basis)if(__builtin_parity(u&x)){ok=false;break;}if(ok)ann.push_back(u);}assert(ann.size()==8);
 B seen,avail;for(int u:ann)seen.set(u);vector<int>xs;for(int x=1;x<1024;x++)if(!seen[x]){bool ok=true;for(int u:ann){seen.set(x^u);if(g[x^u]!=g[x]*(1-2*__builtin_parity(u&Q[0])))ok=false;}if(ok){xs.push_back(x);for(int u:ann)avail.set(x^u);}}
 S Qs;for(int i=0;i<(int)RP.size();i++)if(binary_search(Q.begin(),Q.end(),RP[i]))Qs.set(i);
 auto check=[&](vector<P>&p){B cov;for(auto&c:p){if((c.chars&avail).any()||((c.cent&~cov).none()))continue;if((c.one&Qs).count()+2*(c.two&Qs).count()<c.margin){cov|=c.cent;if(cov.all())return true;}}return false;};
 if(check(p2)){assert(e1.find(id)==e1.end());c1++;}else{assert(e1[id]==xs);if(check(pall)){assert(e2.find(id)==e2.end());c2++;}else assert(e2[id]==xs);}
 id++;}
 assert(id-c1==(int)e1.size()&&id-c1-c2==(int)e2.size());cout<<"PASS "<<id<<" compact flats, "<<c1<<" shallow plus "<<c2<<" deep robust exclusions, "<<e2.size()<<" live flats with exact modes"<<endl;
}
