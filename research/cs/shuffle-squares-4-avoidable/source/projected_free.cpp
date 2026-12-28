#include <bits/stdc++.h>
using namespace std;
using U=__uint128_t;
struct Key{U q;int i,l;bool operator==(const Key&b)const{return q==b.q&&i==b.i&&l==b.l;}};
struct Hash{size_t operator()(const Key&x)const{return (uint64_t)x.q*0x9e3779b97f4a7c15ULL^((uint64_t)(x.q>>64)*0xc2b2ae3d27d4eb4fULL)^x.i*32131^x.l;}};
bool rec(const string&w,int i,int j,U q,int len,unordered_set<Key,Hash>&seen){
 if(i==j)return len==0;
 if(len>j-i)return false;
 Key key{q,i,len};
 if(seen.count(key))return false;
 int a=w[i]-'0';
 // remaining queue must be a subsequence of remaining suffix
 U z=q;int k=0;
 for(int h=i;h<j&&k<len;h++)if((z&3)==(w[h]-'0')){z>>=2;k++;}
 if(k<len){seen.insert(key);return false;}
 if(len&&((q&3)==a)&&rec(w,i+1,j,q>>2,len-1,seen))return true;
 if(rec(w,i+1,j,q|((U)a<<(2*len)),len+1,seen))return true;
 seen.insert(key);return false;
}
bool bad(const string&w){int p=0,n=w.size();for(int i=n-1;i>=0;i--){p^=1<<(w[i]-'0');if(p)continue;unordered_set<Key,Hash> S;if(rec(w,i,n,0,0,S))return true;}return false;}
bool badProj(const string&w){int n=w.size();auto v=[](char x){return min(x,'2');};for(int k=1;k*2<=n;k++){bool eq=true;for(int i=n-2*k;i<n-k;i++)if(v(w[i])!=v(w[i+k])){eq=false;break;}if(eq)return true;}return false;}
int main(int argc,char**argv){
 int N=atoi(argv[1]);vector<string> F{""},G;string maxw;
 for(int n=1;n<=N;n++){G.clear();uint64_t proj=0,tests=0;for(auto&w:F)for(char c='0';c<='3';c++){
 // symmetry within classes {0,1}, {2,3}
 if(c=='1'&&w.find('0')==string::npos)continue;
 if(c=='3'&&w.find('2')==string::npos)continue;
 auto z=w+c;if(badProj(z))continue;proj++;if(bad(z))continue;G.push_back(z);
 if(G.size()>1000000){cout<<"cap at "<<n<<endl;return 0;}
 }
 F.swap(G);cout<<n<<" projected "<<proj<<" free "<<F.size()<<" example "<<(F.empty()?"":F[0])<<endl;
 if(F.empty())break;
 }
}
