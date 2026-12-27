#include<bits/stdc++.h>
using namespace std;using V=vector<int>;
int v,d,m,L;V alpha,Beta,F,conv;long long pairs=0,paritypass=0,minpass=0,full=0,pass=0;int norm;
int dot(int u,const V&a){int s=0;for(int i=0;i<m;i++)s+=(__builtin_popcount(i&u)&1)?-a[i]:a[i];return s;}
bool span(const V&a){for(int q=1;q<m;q++)if(abs(dot(q,a))==5)return false;return true;}
V convolution(const V&a,const V&b){V c(m);for(int i=0;i<m;i++)for(int j=0;j<m;j++)c[i^j]+=a[i]*b[j];return c;}
bool check(){
 for(int q=1;q<m;q++){
  int x=dot(q,F),a=2*dot(q,alpha),b=2*dot(q,Beta);
  if(abs(x+8)+abs(a+b)>16||abs(x-8)+abs(a-b)>16)return false;
 }
 auto f1=convolution(F,alpha),f2=convolution(F,Beta);
 for(int q=0;q<m;q++)if(f1[q]+8*Beta[q]<2*L||f2[q]+8*alpha[q]<2*L)return false;
 auto f0=convolution(F,F),a0=convolution(alpha,alpha),b0=convolution(Beta,Beta);
 for(int q=1;q<m;q++)if(f0[q]+2*a0[q]+2*b0[q]<8*L)return false;
 if((f0[0]-22)/2+12+(a0[0]-5)+(b0[0]-5)+3<4*L-1)return false;
 return true;
}
void test(){
 pairs++;conv=convolution(alpha,Beta);int lo=0,odd=0;for(int q=0;q<m;q++){odd+=conv[q]&1;F[q]=max(0,(L-conv[q]+1)/2);lo+=F[q];}
 if(odd>5)return;paritypass++;if(lo>22)return;minpass++;
 function<void(int,int)> rec=[&](int i,int left){
  if(i==m-1){F[i]+=left;full++;if(check()){pass++;cout<<"PROFILE "<<v<<" A";for(int x:alpha)cout<<" "<<x;cout<<" B";for(int x:Beta)cout<<" "<<x;cout<<" F";for(int x:F)cout<<" "<<x;cout<<endl;}F[i]-=left;return;}
  for(int z=0;z<=left;z++){F[i]+=z;rec(i+1,left-z);F[i]-=z;}
 };
 rec(0,22-lo);
}
int main(int argc,char**argv){
 v=atoi(argv[1]);d=6-v;m=1<<d;L=1<<v;alpha.assign(m,0);Beta.assign(m,0);F.assign(m,0);
 vector<V> list;V a(m);
 function<void(int,int)>gen=[&](int i,int left){if(i==m-1){a[i]=left;if(span(a))list.push_back(a);a[i]=0;return;}for(int z=0;z<=left;z++){a[i]=z;gen(i+1,left-z);}a[i]=0;};
 gen(0,5);cerr<<"dim "<<d<<" full rank multisets "<<list.size()<<endl;
 // Normalize alpha in dim4 to simplex. In dim3 use every alpha, including labels with repeats.
 if(d==4){alpha[0]=alpha[1]=alpha[2]=alpha[4]=alpha[8]=1;for(auto&b:list){Beta=b;test();}}
 else for(auto&a:list){alpha=a;for(auto&b:list){Beta=b;test();}}
 cerr<<"pairs "<<pairs<<" paritypass "<<paritypass<<" minpass "<<minpass<<" full "<<full<<" pass "<<pass<<endl;
}
