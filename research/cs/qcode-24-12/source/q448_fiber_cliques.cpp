#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
struct Key{U one,two;bool operator==(const Key&x)const{return one==x.one&&two==x.two;}};
struct Hash{size_t operator()(const Key&x)const{return x.one^(x.two*0x9e3779b97f4a7c15ULL);}};
int n[64],id;U allowed,twice;unordered_map<Key,int,Hash> seen;int sel[16],maxk;long long nodes;
void rec(int k,U cand,U one,U two){
 nodes++;maxk=max(maxk,k);
 seen[{one,two}]=k;
 while(cand){int p=__builtin_ctzll(cand);cand&=cand-1;U o=one,t=two;bool ok=true;for(int j=0;j<k;j++){U b=1ULL<<(p^sel[j]);if(t&b || ((o&b)&&!(twice&b))){ok=false;break;}if(o&b)t|=b;else o|=b;}if(!ok)continue;U a=0;for(U c=cand;c;c&=c-1){int v=__builtin_ctzll(c);if(allowed>>(v^p)&1)a|=1ULL<<v;}sel[k]=p;rec(k+1,a,o,t);}
}
int main(){ifstream f("/tmp/q448-fiber-input.txt");while(f>>id){allowed=twice=0;for(int i=0;i<64;i++){f>>n[i];if(i&&n[i])allowed|=1ULL<<i;if(i&&n[i]==2)twice|=1ULL<<i;}seen.clear();maxk=0;nodes=0;sel[0]=0;rec(1,allowed,0,0);cout<<id<<" nodes "<<nodes<<" unique "<<seen.size()<<" maxsize "<<maxk<<endl;ofstream out("/tmp/q448-fiber-"+to_string(id)+".txt");for(auto [K,k]:seen)out<<k<<" "<<K.one<<" "<<K.two<<"\n";}}
