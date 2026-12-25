#include "halllib.hpp"
long long nodes=0;int depth;string s;
bool check(string const&w){int es=0,used=0;for(int p=0;p<(int)w.size();p++){used|=1<<(w[p]-'0');if(p)es|=1u<<(4*(w[p-1]-'0')+w[p]-'0');}
 if(used!=15)return true;auto m=fast(w,w.size());int missing=0;bool anygood=false;for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b&&(used>>a&1)&&(used>>b&1)&&!(es>>(4*a+b)&1)){missing++;bool good=false;for(int g=0;g<=(int)w.size();g++)if((g<(int)w.size()&&w[g]=='0'+b&&!(m[g]>>a&1))||(g&&w[g-1]=='0'+a&&!(m[g]>>b&1))){good=true;break;}if(good)anygood=true;}if(missing&&!anygood){cout<<"COUNTEREXAMPLE all missing edges blocked word "<<w<<" missing "<<missing<<endl;return false;}return true;}
bool dfs(int k){nodes++;if(!check(s))return false;if((int)s.size()==depth)return true;for(int c=0;c<min(4,k+1);c++){s+='0'+c;bool ok=true;for(int l=1;2*l<=(int)s.size();l++)if(s.compare(s.size()-2*l,l,s,s.size()-l,l)==0){ok=false;break;}if(ok&&!dfs(max(k,c+1)))return false;s.pop_back();}return true;}
int main(){depth=18;bool ok=dfs(0);cout<<"nodes "<<nodes<<" result "<<ok<<endl;return !ok;}
