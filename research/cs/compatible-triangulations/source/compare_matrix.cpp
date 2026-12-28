// Exact minimum pairwise overlap of graph-type bitsets.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(int argc,char**argv){
 if(argc<3)return 2;ifstream in(argv[1],ios::binary);int blocks=atoi(argv[2]);int stride=argc>3?atoi(argv[3]):64;assert(blocks<=stride);
 vector<vector<U>> A;vector<U>x(stride);
 while(in.read((char*)x.data(),stride*sizeof(U)))A.emplace_back(x.begin(),x.begin()+blocks);
 int best=INT_MAX;vector<pair<int,int>> pairs;uint64_t checks=0;
 auto t=chrono::steady_clock::now();
 for(int i=0;i<(int)A.size();i++)for(int j=0;j<i;j++){
  int v=0;
  for(int b=0;b<blocks;b++){
   v+=__builtin_popcountll(A[i][b]&A[j][b]);
   if(v>best)break;
  }
  checks++;
  if(v<best){best=v;pairs.clear();cout<<"NEW "<<best<<" "<<j<<" "<<i<<endl;}
  if(v==best)pairs.push_back({j,i});
  if(!best){cout<<"DISJOINT "<<j<<" "<<i<<endl;goto done;}
 }
 done:
 cout<<"RESULT rows "<<A.size()<<" checks "<<checks<<" min "<<best<<" pairs "<<pairs.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 for(auto[i,j]:pairs)cout<<"PAIR "<<i<<" "<<j<<endl;
}
