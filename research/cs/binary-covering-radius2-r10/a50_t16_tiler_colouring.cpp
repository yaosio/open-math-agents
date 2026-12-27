#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){vector<U>plane;for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)if((a^b)>b)plane.push_back((1ULL<<a)|(1ULL<<b)|(1ULL<<(a^b)));
 string tag,inter;int n,m,keep=0,profiles=0;long long nodes=0;map<int,int>counts;while(cin>>tag>>n>>inter>>m){string str;cin>>str;replace(str.begin(),str.end(),',',' ');stringstream ss(str);int A[16];for(int&i:A)ss>>i;U D=1;for(int i=0;i<16;i++)for(int j=0;j<i;j++)D|=1ULL<<(A[i]^A[j]);vector<U>P;for(U x:plane)if(!(x&D))P.push_back(x);assert(P.size()==n);int sel[6];
 function<bool(int,int,int)>dfs=[&](int y,int used,int mask){nodes++;if(y==6)return true;
 for(int k=0;k<n;k++)if(!(used>>k&1)){int z=mask;bool ok=true;for(int j=0;j<y;j++)if(P[k]&P[sel[j]]){int d=y^j;if(z>>d&1){ok=false;break;}z|=1<<d;}if(ok){sel[y]=k;if(dfs(y+1,used|(1<<k),z))return true;}}return false;};
 profiles++;if(dfs(0,0,0)){keep++;counts[n]++;cout<<"KEEP "<<n<<" ";for(int i:A)cout<<i<<",";cout<<" ";for(int i:sel)cout<<i<<",";cout<<endl;}
 }
 cerr<<"profiles "<<profiles<<" surviving "<<keep<<" nodes "<<nodes<<endl;for(auto [n,c]:counts)cerr<<"tilers "<<n<<" surviving "<<c<<endl;
}
