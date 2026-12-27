#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using W=__uint128_t;
unordered_map<U,unsigned> D;
unordered_map<U,array<unsigned char,128>> maps;
vector<vector<vector<int>>> opt;vector<int>S={4,5,6,7};
long long nodes,sfree,keep,centtotal;
const array<unsigned char,128>& projection(int a,int b,int c){
 int B[7]={};int rank=0;for(int x:{a,b,c})for(int j=6;j>=0;j--)if(x>>j&1){if(B[j])x^=B[j];else{B[j]=x;rank++;break;}}
 assert(rank==3);
 // reduced row echelon form yields unique cache key.
 for(int j=0;j<7;j++)if(B[j])for(int k=j+1;k<7;k++)if(B[k]>>j&1)B[k]^=B[j];
 U key=0;for(int j=0;j<7;j++)key=(key<<7)|B[j];
 auto it=maps.find(key);if(it!=maps.end())return it->second;
 array<unsigned char,128> P;
 for(int x=0;x<128;x++){int v=x;for(int j=6;j>=0;j--)if(B[j]&&(v>>j&1))v^=B[j];int w=0,k=0;for(int j=0;j<7;j++)if(!B[j]){w|=((v>>j)&1)<<k;k++;}assert(k==4);P[x]=w;}
 return maps.emplace(key,P).first->second;
}
bool check_plane(int a,int b,int c,W&cent){
 auto &P=projection(a,b,c);int cols[11],n=0,z=0;for(int x:S){int y=P[x];if(y)cols[n++]=y;else z++;}
 assert(z==4&&n==11);sort(cols,cols+11);U key=0;for(int x:cols)key=(key<<4)|x;
 auto it=D.find(key);if(it==D.end())return false;
 unsigned m=it->second;W newc=0;
 for(int j=0;j<128;j++)if((cent>>j&1)&&(m>>P[j]&1))newc|=W(1)<<j;
 cent=newc;return cent!=0;
}
void work(){
 nodes++;bool has[128]={};for(int x:S)has[x]=true;
 for(int i=0;i<15;i++)for(int j=i+1;j<15;j++)if(has[S[i]^S[j]])return;
 sfree++;W cent=~W(0);
 vector<pair<int,int>> pair[128];set<array<int,4>> Q;
 for(int i=0;i<15;i++)for(int j=i+1;j<15;j++){
  int d=S[i]^S[j];for(auto [a,b]:pair[d]){array<int,4> q={a,b,i,j};sort(q.begin(),q.end());Q.insert(q);}pair[d].push_back({i,j});
 }
 for(auto q:Q)if(!check_plane(S[q[0]],S[q[1]],S[q[2]],cent))return;
 keep++;cout<<"KEEP ";for(int x:S)cout<<x<<",";cout<<" cents ";for(int j=0;j<128;j++)if(cent>>j&1){cout<<j<<",";centtotal++;}cout<<"\n";
}
void rec(int d){if(d==(int)opt.size()){work();return;}for(auto&v:opt[d]){S.insert(S.end(),v.begin(),v.end());rec(d+1);S.resize(S.size()-v.size());}}
int main(){
 ifstream a("a49-19-shared-plane-allowed.keys");U x;while(a>>x)D[x>>4]|=1U<<(x&15);
 int id;while(cin>>id){int C[16]={};for(int i=0;i<11;i++){int v;cin>>v;C[v]++;}assert(C[0]==0);
  opt.clear();for(int v=1;v<16;v++)if(C[v]){
   vector<vector<int>> O;bool bas=(v&(v-1))==0;
   for(int hi=0;hi<2;hi++)for(int m=1;m<16;m++)if(__builtin_popcount((unsigned)m)==C[v]&&(!bas||(hi==0&&(m&1)))){
    vector<int> W;for(int w=0;w<4;w++)if(m>>w&1)W.push_back((v<<3)|(hi<<2)|w);
    O.push_back(W);
   }
   opt.push_back(O);
  }
  nodes=sfree=keep=centtotal=0;rec(0);cerr<<id<<" total "<<nodes<<" sumfree "<<sfree<<" keep "<<keep<<" marked "<<centtotal<<"\n";
 }
}
