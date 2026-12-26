#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 if(argc!=3)return 2;ifstream f(argv[1],ios::binary);int n,m,L,B,C,O,S;
 auto rd=[&](int &v){f.read((char*)&v,4);if(!f)exit(3);};
 rd(n);rd(m);rd(L);rd(B);rd(C);rd(O);rd(S);
 vector<int> shift(B*25),star(B);for(auto &v:shift)rd(v);for(auto &v:star)rd(v);
 vector<uint32_t> nxt(L),queue;queue.reserve(L);vector<uint8_t> z(L,255),seen(L,0);
 auto F=[&](int s){return s%m*5+(s/m+1)%5;};
 auto add=[&](int s,int d){int t=s;do{if(z[t]!=255)exit(4);z[t]=d;nxt[t]=F(t);queue.push_back(t);t=F(t);}while(t!=s);};
 for(int i=0;i<C;i++){int s,t,d;rd(s);rd(t);rd(d);if(z[s]!=255)exit(5);z[s]=d;nxt[s]=t;queue.push_back(s);}
 for(int i=0;i<O;i++){int s,d;rd(s);rd(d);add(s,d);}
 auto swap_edge=[&](int s,int t){if(s%m!=t%m||z[s]==255||z[t]==255||z[t]!=shift[(z[s]*5+(s/m+1)%5)*5+(t/m+1)%5])exit(6);swap(nxt[s],nxt[t]);};
 for(int i=0;i<S;i++){int s,t;rd(s);rd(t);swap_edge(s,t);}
 // Verify terminal coverage without enumerating full five-letter words.
 vector<int> ternary={0};for(int i=0;i<n;i++){vector<int> next;next.reserve(3*ternary.size());for(int s:ternary)for(int a=0;a<3;a++)next.push_back(5*s+a);ternary.swap(next);}
 for(int s:ternary)if(z[s]==255)exit(7);
 cout<<"verified "<<ternary.size()<<" ternary representatives, terminal states "<<queue.size()<<endl;
 size_t initial=queue.size();
 for(size_t i=0;i<queue.size();i++){
  int s=queue[i],a=s/m;
  for(int b=0;b<5;b++){int t=b*m+s%m;if(z[t]!=255)continue;int d=shift[(z[s]*5+(a+1)%5)*5+(b+1)%5];if(d<0||!star[d])continue;add(t,d);swap_edge(s,t);}
 }
 cout<<"greedy added "<<queue.size()-initial<<" states; covered "<<queue.size()<<" of "<<L<<endl;
 if(queue.size()!=size_t(L))return 8;
 // True independent replay of all states and all pair-prefix ranges.
 ofstream out(argv[2],ios::binary);int s=0,c[5]={},lo[5][5]={},hi[5][5]={};int packed=0,power=1,digits=0;
 for(int i=0;i<L;i++){
  if(seen[s])return 9;seen[s]=1;
  int a=s/m,t=nxt[s];if(t/5!=s%m||z[t]!=shift[(z[s]*5+(a+1)%5)*5+t%5])return 10;
  c[a]++;for(int b=0;b<5;b++)for(int d=b+1;d<5;d++){int delta=c[b]-c[d];lo[b][d]=min(lo[b][d],delta);hi[b][d]=max(hi[b][d],delta);}
  packed+=power*a;power*=5;if(++digits==3){out.put(packed);packed=0;power=1;digits=0;}
  s=t;
 }
 if(digits)out.put(packed);
 if(s!=0)return 11;int mx=0;for(int a=0;a<5;a++){if(c[a]!=m)return 12;for(int b=a+1;b<5;b++)mx=max(mx,hi[a][b]-lo[a][b]);}
 cout<<"independent replay "<<L<<" distinct windows, exact max discrepancy "<<mx<<endl;return mx>n?13:0;
}
