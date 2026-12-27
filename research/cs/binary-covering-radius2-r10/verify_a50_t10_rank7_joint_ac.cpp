#include<bits/stdc++.h>
using namespace std;using V=array<int,8>;using H=vector<V>;using B=vector<uint64_t>;H A[512],opt[11][2];V M;
bool tri(const V&a,const V&b,const V&c){for(int j=7;j>=0;j--){int x=(M[j]-a[j])/2,y=(M[j]-b[j])/2,z=(M[j]-c[j])/2,t=x+y-z;if(t<0||t%2||t>2*min(x,y)||x+y-t/2>M[j])return false;}return true;}
int main(){int R;cin>>R;for(int r=0;r<R;r++){int g;cin>>g;for(int&x:M)cin>>x;for(int k=0;k<=10;k++)for(int a=0;a<2;a++){int n;cin>>n;opt[k][a].resize(n);for(auto&v:opt[k][a])for(int&x:v)cin>>x;}if(r!=4)continue;
for(auto sizes:{array<int,4>{0,2,4,4},array<int,4>{1,3,3,3}}){int c1=0,c2=0,p=0;for(int i=0;i<4;i++){for(int j=0;j<sizes[i];j++,p++){if(i&1)c1|=1<<p;if(i&2)c2|=1<<p;}}vector<int>X;for(int x=0;x<512;x++)if(!__builtin_parity(x&c1)&&!__builtin_parity(x&c2)){X.push_back(x);A[x]=x?opt[__builtin_popcount(x)][0]:H{M};}assert(X.size()==128);
bool change=true,bad=false;int pass=0;long long tests=0;
while(change&&!bad){change=false;pass++;vector<int>order=X;sort(order.begin(),order.end(),[](int x,int y){return A[x].size()!=A[y].size()?A[x].size()<A[y].size():x>y;});for(int x:order)if(x){H h;for(auto&a:A[x]){bool ok=true;for(int y:order)if(y&&y!=x){int z=x^y;bool sup=false;auto&Y=A[y];auto&Z=A[z];for(auto&b:Y){for(auto&c:Z){tests++;if(tri(a,b,c)){sup=true;break;}}if(sup)break;}if(!sup){ok=false;break;}}if(ok)h.push_back(a);else change=true;}A[x]=move(h);if(A[x].empty()){bad=true;break;}}
long long n=0;for(int x:X)n+=A[x].size();cout<<"group "<<sizes[0]<<" pass "<<pass<<" domains "<<n<<" tests "<<tests<<" "<<(bad?"BAD":"live")<<endl;}
if(!bad){ofstream o(string("a50-t10-rank7-joint-ac-independent")+to_string(sizes[0])+".in");for(int x:X){o<<x<<" "<<A[x].size();for(auto&v:A[x])for(int a:v)o<<" "<<a;o<<endl;}}}}
}
