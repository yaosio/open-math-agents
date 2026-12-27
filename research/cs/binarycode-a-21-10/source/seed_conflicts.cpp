#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(int argc,char**argv){ifstream f(argv[1]);string s;vector<unsigned>C;while(f>>s)C.push_back(stoul(s,nullptr,2));assert(C.size()==42);vector<int>cnt(43),raw(43);map<U,int> masks;ofstream out(argv[2]);auto start=chrono::steady_clock::now();
for(unsigned w=0;w<(1u<<21);w++)if(__builtin_parity(w)==0){U mask=0;bool seed=false;for(int j=0;j<42;j++){int d=__builtin_popcount(w^C[j]);if(d==0){seed=true;break;}if(d<10)mask|=1ULL<<j;}if(seed)continue;int k=__builtin_popcountll(mask);cnt[k]++;if(k<=16){masks[mask]++;out<<w<<" "<<mask<<"\n";}}
for(auto [m,n]:masks)raw[__builtin_popcountll(m)]++;
for(int k=0;k<=42;k++)if(cnt[k])cout<<k<<" words="<<cnt[k]<<" groups="<<raw[k]<<"\n";cout<<"seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
