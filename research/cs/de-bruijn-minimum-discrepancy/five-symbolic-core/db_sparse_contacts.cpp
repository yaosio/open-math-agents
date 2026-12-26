#include <bits/stdc++.h>
using namespace std;
struct State {int word,node,buffer;};
struct Edge {int a,b,s,t;};
int main(int argc,char**argv){
 if(argc!=3)return 2;ifstream f(argv[1],ios::binary);int m,k,N,B,C,S;f.read((char*)&m,4);f.read((char*)&k,4);f.read((char*)&N,4);f.read((char*)&B,4);f.read((char*)&C,4);f.read((char*)&S,4);
 auto read=[&](size_t n){vector<int>x(n);f.read((char*)x.data(),4*n);if(!f)exit(3);return x;};
 auto ids=read(N*B),shift=read(B*k*k);
 vector<State> ss(S);f.read((char*)ss.data(),S*sizeof(State));if(!f)return 4;
 vector<vector<pair<int,int>>> D(N);for(int i=0;i<N;i++)for(int d=0;d<B;d++)if(ids[i*B+d]>=0)D[i].emplace_back(d,ids[i*B+d]);
 sort(ss.begin(),ss.end(),[&](State a,State b){return make_pair(a.word%m,a.word)<make_pair(b.word%m,b.word);});
 vector<Edge> es;
 auto attach=[&](State s,State t,int a,int b,int d,int x){
  int z=shift[(d*k+a)*k+b];if(z<0)return;
  int y=t.buffer>=0?(z==t.buffer?D[t.node][0].second:-1):ids[t.node*B+z];
  if(y<0||s.node==t.node)return;
  if(x<y)es.push_back({x,y,s.word,t.word});else es.push_back({y,x,t.word,s.word});
 };
 for(size_t i=0,j;i<ss.size();i=j){
  for(j=i+1;j<ss.size()&&ss[j].word%m==ss[i].word%m;j++);
  for(size_t p=i;p<j;p++)for(size_t q=p+1;q<j;q++){
   State s=ss[p],t=ss[q];int a=(s.word/m+1)%k,b=(t.word/m+1)%k;
   if(s.buffer>=0)attach(s,t,a,b,s.buffer,D[s.node][0].second);
   else for(auto [d,x]:D[s.node])attach(s,t,a,b,d,x);
  }
 }
 sort(es.begin(),es.end(),[](Edge a,Edge b){return tie(a.a,a.b,a.s,a.t)<tie(b.a,b.b,b.s,b.t);});
 size_t raw=es.size();es.erase(unique(es.begin(),es.end(),[](Edge a,Edge b){return a.a==b.a&&a.b==b.b;}),es.end());
 ofstream g(argv[2],ios::binary);g.write((char*)es.data(),es.size()*sizeof(Edge));cout<<"raw "<<raw<<" unique "<<es.size()<<" colors "<<C<<" sparse states "<<S<<"\n";
}
