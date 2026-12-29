#include <array>
#include <vector>
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <fstream>
using namespace std;
constexpr int N=12, P=1000000007;
using Mat=array<array<int,N>,N>;
using B4=array<array<int,4>,4>;
const int H[4][4]={{1,1,1,1},{1,1,-1,-1},{1,-1,1,-1},{1,-1,-1,1}};
B4 transform(const B4 &B){B4 X{};for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int a=0;a<4;a++)for(int b=0;b<4;b++)X[i][j]+=H[a][i]*B[a][b]*H[b][j];return X;}
void setpair(Mat&M,int p,int e,int op,bool doS=true,bool doA=true){
 if(op<2){if(doS){int s=op?1:-1;M[p][e]=16*s;M[e][p]=8*s;}return;}
 if(!doA)return; int mask=op-2;
 for(int j=0;j<4;j++){int a=0;for(int k=0;k<4;k++)a+=(1-2*(mask>>k&1))*H[k][j];M[p+2][e+j]=4*a;M[e+j][p+2]=2*a;}
}
int sig(int op){return op<2?op:2;}
int dot(const Mat&M,int i,int j){int v=0;for(int k=0;k<N;k++)v+=M[i][k]*M[k][j];return v;}
int dotSE(const Mat&M,int e,int x){int v=0;for(int k=0;k<N;k++)v+=M[e][k]*M[k][x];return v;}
bool check(const Mat&M){if(M[0][1])return false;for(int s=0;s<2;s++)for(int e:{5,6,7,9,10,11})if(M[s][e])return false;
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j&&M[5+i][9+j])return false;
 for(int e:{5,9})if(M[e][e]!=M[e+1][e+1]||M[e][e]!=M[e+2][e+2])return false;return true;}
Mat multiply(const Mat&A,const Mat&B){Mat C{};for(int i=0;i<N;i++)for(int j=0;j<N;j++){int64_t v=0;for(int k=0;k<N;k++)v+=(int64_t)A[i][k]*B[k][j];C[i][j]=int(v%P);if(C[i][j]<0)C[i][j]+=P;}return C;}
using Opt=array<int,2>;
int main(){
 vector<B4>in;for(int mask=0;mask<64;mask++){B4 B{};int bit=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)B[i][j]=B[j][i]=1-2*(mask>>bit++&1);auto X=transform(B);if(X[1][1]==X[2][2]&&X[1][1]==X[3][3])in.push_back(X);}
 if(in.size()!=10)return 2;
 ifstream fin("cross_reps.txt");int r;vector<int> reps;while(fin>>r)reps.push_back(r);if(reps.size()!=8)return 2;
 uint64_t n_s=0,n_pair=0,n_q2=0,n_q3=0,n_pass=0;
 for(int r:reps){B4 B{};for(int i=0;i<4;i++)for(int j=0;j<4;j++)B[i][j]=1-2*(r>>(4*i+j)&1);auto X=transform(B);
 array<array<vector<Opt>,9>,2>opts;
 for(int block=0;block<2;block++)for(int p=0;p<18;p++)for(int q=0;q<18;q++){
  int val[3]={};for(int j=1;j<=3;j++){for(int k=0;k<4;k++){int v=block?X[k][j]:X[j][k];val[j-1]+=v*v;}for(int o:{p,q})if(o>=2){int a=0;for(int k=0;k<4;k++)a+=(1-2*((o-2)>>k&1))*H[k][j];val[j-1]+=8*a*a;}}
  if(val[0]==val[1]&&val[1]==val[2])opts[block][3*sig(p)+sig(q)].push_back({p,q});
 }
 for(auto I0:in)for(auto I1:in)for(int eps0:{-1,1})for(int eps1:{-1,1})for(int mask=0;mask<16;mask++)if(__builtin_popcount((unsigned)mask)==2){
  Mat base{};base[0][0]=4*eps0;base[1][1]=4*eps1;base[2][2]=-4*eps0;base[3][3]=-4*eps1;
  int b[2][2];for(int i=0;i<2;i++)for(int j=0;j<2;j++)b[i][j]=1-2*(mask>>(2*i+j)&1);for(int a=0;a<2;a++)for(int c=0;c<2;c++){int s=0;for(int i=0;i<2;i++)for(int j=0;j<2;j++)s+=b[i][j]*(a?1-2*i:1)*(c?1-2*j:1);base[2*a][1+2*c]=base[1+2*c][2*a]=2*s;}
  for(int i=0;i<4;i++)for(int j=0;j<4;j++){base[4+i][4+j]=I0[i][j];base[8+i][8+j]=I1[i][j];base[4+i][8+j]=base[8+j][4+i]=X[i][j];}
  for(int s0=0;s0<9;s0++)if(!opts[0][s0].empty())for(int s1=0;s1<9;s1++)if(!opts[1][s1].empty()){
   Mat S=base;for(int p=0;p<2;p++){setpair(S,p,4,opts[0][s0][0][p],true,false);setpair(S,p,8,opts[1][s1][0][p],true,false);}if(dot(S,0,1))continue;++n_s;
   array<vector<Opt>,2>cand;
   for(int block=0;block<2;block++)for(auto o:opts[block][block?s1:s0]){Mat M=S;int e=4+4*block;for(int p=0;p<2;p++)setpair(M,p,e,o[p],false,true);bool ok=true;for(int s=0;s<2;s++)for(int j=1;j<4;j++)if(dot(M,s,e+j))ok=false;if(ok)cand[block].push_back(o);}
   for(auto o:cand[0])for(auto v:cand[1]){++n_pair;Mat M=S;for(int p=0;p<2;p++){setpair(M,p,4,o[p],false,true);setpair(M,p,8,v[p],false,true);}bool ok=true;
    for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b&&dot(M,5+a,9+b))ok=false;if(!ok)continue;++n_q2;
    // modular powers, true candidates must pass all constraints. N^1 already satisfies.
    Mat mm=multiply(M,M); // M may contain negatives; modular mult works
    if(!check(mm)){cerr<<"BUG q2"<<endl;return 3;}
    for(int k=3;k<=11;k++){mm=multiply(mm,M);if(!check(mm)){ok=false;break;}if(k==3)++n_q3;}
    if(ok){++n_pass;cout<<"SURVIVOR "<<r<<" "<<eps0<<eps1<<" "<<mask<<" "<<o[0]<<","<<o[1]<<" "<<v[0]<<","<<v[1]<<"\n";for(int i=0;i<N;i++){for(int j=0;j<N;j++)cout<<M[i][j]<<" ";cout<<"\n";} }
   }
  }
 }
 cerr<<"rep "<<r<<" cumulative "<<n_s<<" "<<n_pair<<" "<<n_q2<<" "<<n_q3<<" "<<n_pass<<endl;
 }
 cerr<<"FINAL "<<n_s<<" "<<n_pair<<" "<<n_q2<<" "<<n_q3<<" "<<n_pass<<endl;
}
