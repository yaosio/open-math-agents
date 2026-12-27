#include<bits/stdc++.h>
using namespace std;
int N=49;vector<int> W={1,-3,5,-7,9,-11,13};int a[8],n[8];long long valid=0;set<array<int,9>>types;
int bit(int x){return __builtin_popcount((unsigned)x)&1;}
void solve(int i){
 if(i<8){for(int v:W){a[i]=v;solve(i+1);}return;}
 int q[8]{},num=0;
 for(int i=1;i<8;i++){q[i]=((a[i]-1)/4)&1;num+=q[i];}if(num&1)return;
 for(int x=0;x<8;x++){int v=49;for(int j=1;j<8;j++)v+=bit(x&j)?-a[j]:a[j];if(v<0||v%8)return;n[x]=v/8;}
 int vert=0;for(int x:n)vert+=x*(x-1)/2;if(vert<127)return;
 for(int d=1;d<8;d++){int c=0;for(int i=0;i<8;i++)if(i<(i^d))c+=n[i]*n[i^d];if(c<128)return;}
 int polar[3]{};for(int it=0;it<3;it++)for(int jt=0;jt<3;jt++)if(q[(1<<it)^(1<<jt)]^q[1<<it]^q[1<<jt])polar[it]|=1<<jt;
 int r=0;for(int i=0;i<3;i++)if(polar[i]){int h=__builtin_ctz((unsigned)polar[i]);for(int j=i+1;j<3;j++)if(polar[j]>>h&1)polar[j]^=polar[i];r++;}
 array<int,9>h{};for(int i=1;i<8;i++)h[find(W.begin(),W.end(),a[i])-W.begin()]++;h[7]=r;h[8]=num;types.insert(h);valid++;
}
int main(){auto start=chrono::steady_clock::now();solve(1);cerr<<"ordered patterns "<<valid<<" distinct histotypes "<<types.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";for(auto x:types){for(int v:x)cout<<v<<" ";cout<<"\n";}}
