#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
unordered_set<U>D;
vector<vector<vector<int>>> opt;
vector<int>S={4,5,6,7};long long nodes,sfree,keep;
int projMap[128];
bool check_plane(int a,int b,int c){
 int B[7]={a,b,c};bool seen[128]={};seen[0]=seen[a]=seen[b]=seen[c]=seen[a^b]=seen[a^c]=seen[b^c]=seen[a^b^c]=true;
 int k=3;fill(seen,seen+128,false);for(int m=0;m<8;m++){int x=0;for(int i=0;i<3;i++)if(m>>i&1)x^=B[i];seen[x]=true;}
 for(int i=0;i<7;i++)if(!seen[1<<i]){
  int v=1<<i;B[k++]=v;bool t[128];copy(seen,seen+128,t);for(int x=0;x<128;x++)if(t[x])seen[x^v]=true;
 }
 assert(k==7);
 for(int m=0;m<128;m++){int x=0;for(int i=0;i<7;i++)if(m>>i&1)x^=B[i];projMap[x]=m>>3;}
 int cols[10],n=0,z=0;for(int x:S){int y=projMap[x];if(y)cols[n++]=y;else z++;}
 assert(z==4&&n==10);sort(cols,cols+10);U key=0;for(int x:cols)key=(key<<4)|x;
 return D.count(key);
}
void work(){
 nodes++;bool has[128]={};for(int x:S)has[x]=true;
 for(int i=0;i<14;i++)for(int j=i+1;j<14;j++)if(has[S[i]^S[j]])return;
 sfree++;
 // each unordered plane through its first 3 points, fourth > third in current indexing.
 int pos[128];fill(pos,pos+128,-1);for(int i=0;i<14;i++)pos[S[i]]=i;
 for(int i=0;i<14;i++)for(int j=i+1;j<14;j++)for(int k=j+1;k<14;k++){
  int l=pos[S[i]^S[j]^S[k]];if(l<=k)continue;
  if(!check_plane(S[i],S[j],S[k]))return;
 }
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
