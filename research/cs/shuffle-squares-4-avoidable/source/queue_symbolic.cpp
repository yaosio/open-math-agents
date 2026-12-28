// Exact queue language represented as a hash-consed suffix-sharing trie.
// L_{i+1} = (L_i · a) union (a^{-1}L_i), then intersect with
// subsequences of remaining input. All operations preserve actual reachability.
#define main orig_main
#include "projected_free.cpp"
#undef main
struct TNode{array<int,4> c;bool term;bool operator==(const TNode&b)const{return term==b.term&&c==b.c;}};
struct THash{size_t operator()(const TNode&x)const{uint64_t h=x.term;for(int a:x.c)h=h*0x9e3779b97f4a7c15ULL+a;return h;}};
struct SymQueue{
 vector<TNode>N;unordered_map<TNode,int,THash>intern;unordered_map<uint64_t,int>mergeCache,appCache,trimCache;vector<array<int,4>>next;int n;
 int make(TNode x){if(!x.term&&x.c==array<int,4>{0,0,0,0})return 0;auto[it,fresh]=intern.emplace(x,N.size());if(fresh)N.push_back(x);return it->second;}
 int uni(int a,int b){if(!a)return b;if(!b||a==b)return a;if(a>b)swap(a,b);uint64_t key=(uint64_t(a)<<32)|uint32_t(b);auto it=mergeCache.find(key);if(it!=mergeCache.end())return it->second;auto x=N[a],y=N[b];for(int c=0;c<4;c++)x.c[c]=uni(x.c[c],y.c[c]);x.term|=y.term;int r=make(x);mergeCache.emplace(key,r);return r;}
 int append(int a,int c){if(!a)return 0;uint64_t key=uint64_t(a)*4+c;auto it=appCache.find(key);if(it!=appCache.end())return it->second;auto x=N[a];for(int j=0;j<4;j++)x.c[j]=append(x.c[j],c);if(x.term)x.c[c]=uni(x.c[c],1);x.term=false;int r=make(x);appCache.emplace(key,r);return r;}
 int trim(int a,int pos){if(!a)return 0;uint64_t key=(uint64_t(a)<<8)|pos;auto it=trimCache.find(key);if(it!=trimCache.end())return it->second;auto x=N[a];for(int c=0;c<4;c++){int j=next[pos][c];x.c[c]=(j==n)?0:trim(x.c[c],j+1);}int r=make(x);trimCache.emplace(key,r);return r;}
 bool test(const string&w){
  n=w.size();assert(n<256);N.clear();intern.clear();mergeCache.clear();appCache.clear();trimCache.clear();
  N.push_back({{0,0,0,0},false});make({{0,0,0,0},true});next.resize(n+1);next[n].fill(n);for(int i=n-1;i>=0;i--){next[i]=next[i+1];next[i][w[i]-'0']=i;}
  int root=1;for(int i=0;i<n;i++){int c=w[i]-'0';auto pop=N[root].c[c];root=trim(uni(append(root,c),pop),i+1);if(!root)return false;}
  return N[root].term;
 }
};
bool base(const string&w){unordered_set<Key,Hash>S;return rec(w,0,w.size(),0,0,S);}
int main(int argc,char**argv){
 mt19937 rng(42);SymQueue m;vector<string> W;
 for(int t=1;t<argc;t++){string x=argv[t];for(int j=2;j<=int(x.size());j++)for(int i=0;i<j;i++){int p=0;for(int k=i;k<j;k++)p^=1<<(x[k]-'0');if(!p)W.push_back(x.substr(i,j-i));}}
 for(int i=0;i<10000;i++){int n=2+(rng()%32)*2;string w;int p=0;for(int j=0;j<n;j++){int a=rng()%4;while(j&&a==w.back()-'0')a=rng()%4;w+='0'+a;p^=1<<a;}if(!p)W.push_back(w);}
 using C=chrono::steady_clock;auto t=C::now();vector<char>out;for(auto&w:W)out.push_back(base(w));double a=chrono::duration<double>(C::now()-t).count();t=C::now();int i=0;size_t mx=0;for(auto&w:W){bool z=m.test(w);if(z!=out[i]){cerr<<"MISMATCH "<<w<<endl;return 1;}i++;mx=max(mx,m.N.size());}double b=chrono::duration<double>(C::now()-t).count();cout<<W.size()<<" cases same; baseline "<<a<<" seconds, symbolic "<<b<<" seconds, max nodes "<<mx<<endl;
}
