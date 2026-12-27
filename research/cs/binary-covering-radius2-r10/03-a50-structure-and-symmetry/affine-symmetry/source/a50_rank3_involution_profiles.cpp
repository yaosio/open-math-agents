#include<bits/stdc++.h>
using namespace std;int p[8];long long cand=0,pass=0;map<int,int> hist;
int main(){function<void(int,int)>rec=[&](int d,int left){if(d==7){p[d]=left;for(int i=1;i<8;i++)if(p[i]>12)return;cand++;
 for(int q=1;q<8;q++){int w=0;for(int a=0;a<8;a++)w+=(__builtin_popcount(q&a)&1)?-p[a]:p[a];if(abs(w)>7)return;}
 int cap=p[0]*(2*p[0]-1);for(int i=1;i<8;i++)cap+=p[i]*(p[i]-1)+(p[i]>0);if(cap<127)return;
 for(int q=1;q<8;q++){int c=0;for(int a=0;a<8;a++)c+=p[a]*p[a^q];if(c<64)return;}
 pass++;hist[2*p[0]]++;for(int i:p)cout<<i<<" ";cout<<'\n';return;}
 for(int i=0;i<=left&&(d==0||i<=12);i++){p[d]=i;rec(d+1,left-i);}
};rec(0,25);cerr<<"cand "<<cand<<" pass "<<pass<<endl;for(auto [a,n]:hist)cerr<<a<<" "<<n<<endl;}
