#include "bitslib.hpp"
struct I{int a,b,g,l,c;};
vector<I> intervals(string const&w){int n=w.size();vector<I>v;vector<array<bool,4>>seen(n+1);vector<int>L(n+1),R(n+1);
 for(int l=2;2*l<=n+1;l++){L[0]=0;for(int g=1;g+l-2<n;g++)L[g]=w[g-1]==w[g+l-2]?L[g-1]+1:0;R[n-l]=0;for(int g=n-l-1;g>=0;g--)R[g]=w[g]==w[g+l]?R[g+1]+1:0;
 for(int g=0;g<=n-l;g++){int c=w[g+l-1]-'0';if(L[g]+R[g]>=l-1&&!seen[g][c]&&g<n&&c!=w[g]-'0'&&(g==0||c!=w[g-1]-'0')){seen[g][c]=1;v.push_back({g-L[g],g+R[g],g,l,c});}}}
 return v;}
int hall(string const&w,vector<I>v){int n=w.size();array<int,4> last;last.fill(-1);for(int j=0;j<n;j++)last[w[j]-'0']=j;set<int>s;for(int j=0;j<n;j++)if(last[w[j]-'0']!=j)s.insert(j);sort(v.begin(),v.end(),[](I x,I y){return x.b<y.b||(x.b==y.b&&x.a<y.a);});int k=0;for(auto q:v){auto it=s.lower_bound(q.a);if(it!=s.end()&&*it<q.b){s.erase(it);k++;}}return v.size()-k;}
string safeGen(mt19937_64&r,int n){string w;vector<unsigned>tried(1);while((int)w.size()<n){unsigned choices=15^tried.back();if(!choices){if(w.empty())abort();w.pop_back();tried.pop_back();continue;}unsigned k=r()%__builtin_popcount(choices);while(k--)choices&=choices-1;int c=__builtin_ctz(choices);tried.back()|=1u<<c;w+='0'+c;bool ok=true;for(int l=1;2*l<=(int)w.size();l++)if(w.compare(w.size()-2*l,l,w,w.size()-l,l)==0){ok=false;break;}if(ok)tried.push_back(0);else w.pop_back();}return w;}
