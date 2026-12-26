#include <bits/stdc++.h>
using namespace std;
int R=13,P[20]={0,1,2,4,8,16},C[32],base[26];long long nodes=0,all=0,pass=0,good=0,choices=0;map<vector<int>,int>hist;vector<int>canon;
int need=2;
void dfs(int k,int start){if(k==R){
 ++all;for(int g=1;g<32;g++)if(C[g]<2)return;++pass;
 int eligible=0;vector<int>E;
 for(int i=0;i<R;i++){bool ok=true;for(int j=0;j<R;j++)if(i!=j&&C[P[i]^P[j]]==2){ok=false;break;}if(ok){eligible++;E.push_back(P[i]);}}
 if(eligible<need)return;++good;choices+=eligible*(eligible-1)/2; vector<int>h(8);for(int g=1;g<32;g++)++h[C[g]];hist[h]++;
 if(good<=12){cout<<"support ";for(int i=0;i<R;i++)cout<<P[i]<<",";cout<<" eligible ";for(int x:E)cout<<x<<",";cout<<" hist ";for(int x:h)cout<<x<<",";cout<<endl;}
 return;
 }
 for(int i=start;i<=26-(R-k);i++){
  int x=base[i];P[k]=x;for(int j=0;j<k;j++)C[x^P[j]]++;
  dfs(k+1,i+1);
  for(int j=0;j<k;j++)C[x^P[j]]--;
 }
}
int main(int argc,char**argv){if(argc>1)R=atoi(argv[1]);if(argc>2)need=atoi(argv[2]);int b=0;for(int x=1;x<32;x++)if(x&(x-1))base[b++]=x;assert(b==26);for(int i=0;i<6;i++)for(int j=0;j<i;j++)C[P[i]^P[j]]++;auto t=chrono::steady_clock::now();dfs(6,0);cout<<"all "<<all<<" pass "<<pass<<" good "<<good<<" choices "<<choices<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;for(auto&[h,n]:hist){for(int z:h)cout<<z<<",";cout<<" count "<<n<<endl;}}
