#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using B=bitset<1024>;using S=bitset<128>;int R[1024],g[1024],r[1024],W[1024];vector<int>RP;struct P{int d,j,margin,tar;vector<int>chars,b;B cent;S one,two;};vector<P>cs;
struct Local{U modes;S cell;int outside,tar;const B*cent;int margin;};
int main(int argc,char**argv){ifstream pp(argv[1]),cand(argv[2]);for(int i=0;i<1024;i++){cin>>R[i];if(R[i])RP.push_back(i);}for(int &x:g)cin>>x;int d,j,margin;while(pp>>d>>j>>margin){vector<int>b(d),K={0};for(int &x:b)pp>>x;for(int x:b){int n=K.size();for(int i=0;i<n;i++)K.push_back(K[i]^x);}P p;p.d=d;p.j=j;p.margin=margin;p.tar=208/(1<<d)-(j==0?6:0);p.b=b;for(int u:K)if(u)p.chars.push_back(u);for(int x=0;x<1024;x++){bool ok=true;for(int u:b)if(__builtin_parity(u&x)){ok=false;break;}if(ok)p.cent.set(x);}for(int i=0;i<(int)RP.size();i++){int h=0;for(int k=0;k<d;k++)h|=__builtin_parity(RP[i]&b[k])<<k;if(h==j)(R[RP[i]]==1?p.one:p.two).set(i);}cs.push_back(p);}
 sort(cs.begin(),cs.end(),[](auto&a,auto&b){return a.margin>b.margin;});
 vector<B>orth(1024);for(int u=0;u<1024;u++)for(int c=0;c<1024;c++)if(!__builtin_parity(u&c))orth[u].set(c);
 int id,n,M,cv,ci;U sub;bool more=bool(cand>>ci>>sub);long long cnt=0,ill=0,pre=0,new2=0,new3=0,live=0;
 while(cin>>id>>n>>M>>cv){int K[8];for(int &x:K)cin>>x;vector<int>xs(n);for(int &x:xs)cin>>x;if(n>40)continue;if(!more||ci!=id)continue;
 vector<int>Q;for(int x=0;x<1024;x++){bool ok=true;for(int k:K)if(__builtin_parity(x&(k&1023))!=(k>>10)){ok=false;break;}if(ok)Q.push_back(x);}assert(Q.size()==128);
 int mode[1024];fill(mode,mode+1024,-1);for(int i=0;i<n;i++)for(int k:K)mode[xs[i]^(k&1023)]=i;
 S QQ;for(int i=0;i<(int)RP.size();i++){int x=RP[i];if(binary_search(Q.begin(),Q.end(),x))QQ.set(i);}vector<Local>loc;
 for(auto&p:cs){U v=0;for(int x:p.chars)if(mode[x]>=0)v|=1ULL<<mode[x];int outside=p.tar+p.margin-(p.one&QQ).count()-2*(p.two&QQ).count();S c;for(int i=0;i<128;i++){int h=0;for(int k=0;k<p.d;k++)h|=__builtin_parity(Q[i]&p.b[k])<<k;if(h==p.j)c.set(i);}loc.push_back({v,c,outside,p.tar,&p.cent,outside-p.tar});}
 sort(loc.begin(),loc.end(),[](auto&a,auto&b){return a.margin>b.margin;});
 while(more&&ci==id){cnt++;int total=0;S one,two;bool illegal=false;copy(R,R+1024,r);for(int j=0;j<128;j++){int x=Q[j],v=R[x];for(int i=0;i<n;i++)if(sub>>i&1)v+=g[xs[i]]*(1-2*__builtin_parity(x&xs[i]));v=(v%3+3)%3;r[x]=v;total+=v;if(x==0&&v)illegal=true;if(v==1)one.set(j);if(v==2)two.set(j);}assert(total<=M);
  U cursub=sub;more=bool(cand>>ci>>sub);
  if(illegal){ill++;continue;}B covered;
  for(auto&p:loc){if((p.modes&cursub)||(p.cent&&(*p.cent&~covered).none()))continue;int m=p.outside+(p.cell&one).count()+2*(p.cell&two).count();if(m>p.tar||(p.tar-m)%3){covered|=*p.cent;if(covered.all())break;}}
  if(covered.all()){pre++;continue;}
  int s=accumulate(r,r+1024,0);assert((202-s)%3==0&&s<=202);int m=(202-s)/3;
  copy(r,r+1024,W);for(int k=1;k<1024;k*=2)for(int i=0;i<1024;i+=2*k)for(int j=i;j<i+k;j++){int a=W[j],b=W[j+k];W[j]=a+b;W[j+k]=a-b;}for(int j=1;j<1024;j++)assert((W[j]%3+3)%3!=1);
  vector<int>F;for(int x=1;x<1024;x++)if(W[x]%3==0)F.push_back(x);
  for(int a:F){for(int b:F){if(a>=b||b>(a^b)||W[a^b]%3)continue;B c=orth[a]&orth[b];if((c&~covered).none())continue;int x=(-6-W[a])/3,y=(-6-W[b])/3,z=(-6-W[a^b])/3;int v[4]={m+x+y+z,m-x+y-z,m+x-y-z,m-x-y+z};bool bad=false;for(int h:v)if(h<0||h%4)bad=true;if(bad)covered|=c;if(covered.all())break;}if(covered.all())break;}
  if(covered.all()){new2++;continue;}
  // 3D fixed-character marginal, true 20/26 cell masses.
  for(int a:F){for(int b:F){if(a>=b||b>(a^b)||W[a^b]%3)continue;B c=orth[a]&orth[b];if((c&~covered).none())continue;
   for(int h:F){if(h<=(a^b)||W[a^h]%3||W[b^h]%3||W[a^b^h]%3)continue;B cc=c&orth[h];if((cc&~covered).none())continue;int U[8]={0,a,b,a^b,h,a^h,b^h,a^b^h};bool bad=false;for(int t=0;t<8;t++){int sum=m;for(int j=1;j<8;j++)sum+=(-6-W[U[j]])/3*(1-2*__builtin_parity(j&t));if(sum<0||sum%8){bad=true;break;}}if(bad)covered|=cc;if(covered.all())break;}if(covered.all())break;}if(covered.all())break;}
  if(covered.all()){new3++;continue;}
  live++;cout<<"LIVE "<<id<<" "<<cursub<<" "<<1024-covered.count();for(int c=0;c<1024;c++)if(!covered[c])cout<<" "<<c;cout<<endl;
 }
 }
 assert(!more);cerr<<"candidates "<<cnt<<" illegal "<<ill<<" seed cert "<<pre<<" new2 "<<new2<<" new3 "<<new3<<" live "<<live<<endl;
}
