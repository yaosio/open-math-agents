#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
unordered_set<U>D;
vector<vector<vector<int>>> opt;
vector<int>S={4,5,6,7};long long nodes,sfree,keep;
int projMap[128];
bool check_plane(int a,int b,int c){
 // independent Gaussian quotient by the three plane vectors.
 int B[7]={};int rank=0;
 for(int x:{a,b,c}){for(int j=6;j>=0;j--)if(x>>j&1){if(B[j])x^=B[j];else{B[j]=x;rank++;break;}}}
 assert(rank==3);
 for(int x=0;x<128;x++){int v=x;for(int j=6;j>=0;j--)if(B[j]&&(v>>j&1))v^=B[j];int w=0,k=0;for(int j=0;j<7;j++)if(!B[j]){w|=((v>>j)&1)<<k;k++;}assert(k==4);projMap[x]=w;}
 int cols[10],n=0,z=0;for(int x:S){int y=projMap[x];if(y)cols[n++]=y;else z++;}
 assert(z==4&&n==10);sort(cols,cols+10);U key=0;for(int x:cols)key=(key<<4)|x;
 return D.count(key);
}
void work(){
 nodes++;bool has[128]={};for(int x:S)has[x]=true;
 for(int i=0;i<14;i++)for(int j=i+1;j<14;j++)if(has[S[i]^S[j]])return;
 sfree++;
 // independent pair-sum enumeration, with collision defining a plane.
 vector<pair<int,int>> P[128];set<array<int,4>> Q;
 for(int i=0;i<14;i++)for(int j=i+1;j<14;j++){
  int d=S[i]^S[j];for(auto [a,b]:P[d]){array<int,4> v={a,b,i,j};sort(v.begin(),v.end());Q.insert(v);}P[d].push_back({i,j});
 }
 for(auto v:Q)if(!check_plane(S[v[0]],S[v[1]],S[v[2]]))return;
 keep++;cout<<"KEEP ";for(int x:S)cout<<x<<",";cout<<"\n";
}
void rec(int d){if(d==(int)opt.size()){work();return;}for(auto&v:opt[d]){S.insert(S.end(),v.begin(),v.end());rec(d+1);S.resize(S.size()-v.size());}}
int main(){
 ifstream a("a49-B18-root8-allowed.keys");U x;while(a>>x)D.insert(x);
 int id;while(cin>>id){int C[16]={};for(int i=0;i<10;i++){int v;cin>>v;C[v]++;}assert(C[0]==0);
  opt.clear();for(int v=1;v<16;v++)if(C[v]){
   vector<vector<int>> O;
   bool bas=(v&(v-1))==0;
   for(int hi=0;hi<2;hi++)for(int m=1;m<16;m++)if(__builtin_popcount((unsigned)m)==C[v]&&(!bas||(hi==0&&(m&1)))){
    vector<int> W;for(int w=0;w<4;w++)if(m>>w&1)W.push_back((v<<3)|(hi<<2)|w);
    O.push_back(W);
   }
   opt.push_back(O);
  }
  nodes=sfree=keep=0;rec(0);cerr<<id<<" total "<<nodes<<" sumfree "<<sfree<<" keep "<<keep<<"\n";
 }
}
