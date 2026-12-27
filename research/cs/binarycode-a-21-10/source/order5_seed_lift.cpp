#include <bits/stdc++.h>
using namespace std;using U=uint64_t;unsigned r5(unsigned a){return ((a<<1)&31)|(a>>4);}unsigned rot(unsigned w){unsigned r=0;for(int q=0;q<20;q+=5)r|=r5(w>>q&31)<<q;return r;}
unsigned fixed(int f){unsigned r=0;for(int j=0;j<4;j++)if(f>>j&1)r|=31<<(5*j);return r;}
bool edge(unsigned x,unsigned y){for(int i=0;i<5;i++){if(__builtin_popcount(x^y)<9)return false;y=rot(y);}return true;}
long long nodes=0;vector<unsigned>answer;bool clique(vector<unsigned>v,int k,vector<unsigned>&path){nodes++;if(!k){answer=path;return true;}while((int)v.size()>=k){unsigned w=v.back();v.pop_back();vector<unsigned>n;n.reserve(v.size());for(auto x:v)if(edge(w,x))n.push_back(x);path.push_back(w);if(clique(move(n),k-1,path))return true;path.pop_back();}return false;}
int main(int argc,char**argv){int retainMin=argc>1?atoi(argv[1]):3;ifstream sf("a21-binary-code/seeds/orbit-order-42.txt");string s;vector<unsigned>C;while(sf>>s)C.push_back(stoul(s,nullptr,2)>>1);vector<unsigned>seed;for(int i=0;i<40;i+=5){unsigned x=C[i],y=x;for(int j=0;j<4;j++){y=rot(y);x=min(x,y);}seed.push_back(x);}unsigned F0=C[40],F1=C[41];assert(rot(F0)==F0&&rot(F1)==F1);ifstream f("/tmp/a21-order5-orbits.txt");unsigned w;vector<unsigned>all;while(f>>w)all.push_back(w);auto start=chrono::steady_clock::now();
for(int j=0;j<16;j++){unsigned F2=fixed(j);if(__builtin_popcount(F2^F0)<9||__builtin_popcount(F2^F1)<9)continue;vector<pair<unsigned,int>> candidates;int valid=0;for(int i=0;i<8;i++)if(__builtin_popcount(seed[i]^F2)>=9)valid|=1<<i;
 for(auto w:all){if(__builtin_popcount(w^F0)<9||__builtin_popcount(w^F1)<9||__builtin_popcount(w^F2)<9)continue;int mask=0;for(int i=0;i<8;i++)if(edge(w,seed[i]))mask|=1<<i;candidates.emplace_back(w,mask);}
 cout<<"fixedThird="<<j<<" validSeedOrbits="<<__builtin_popcount(valid)<<" candidates="<<candidates.size()<<"\n"<<flush;long long check=0;for(int k=8;k>=retainMin;k--){long long maxcand=0,count=0,before=nodes;for(int D=valid;;D=(D-1)&valid){if(__builtin_popcount(D)==k){vector<unsigned>v;for(auto [w,mask]:candidates)if((mask&D)==D)v.push_back(w);maxcand=max(maxcand,(long long)v.size());count++;vector<unsigned>path;if(clique(move(v),8-k,path)){ofstream out("a21-binary-code/experiments/order5-seed-answer.txt");auto write=[&](unsigned a){out<<bitset<21>((a<<1)|__builtin_parity(a))<<"\n";};write(F0);write(F1);write(F2);for(int i=0;i<8;i++)if(D>>i&1)for(int x=0,w=seed[i];x<5;x++,w=rot(w))write(w);for(unsigned a:answer)for(int x=0;x<5;x++,a=rot(a))write(a);cout<<"FOUND third "<<j<<" retain "<<k<<"\n";return 0;}}
 if(!D)break;}
 if(count)cout<<" retain="<<k<<" subsets="<<count<<" maxCandidates="<<maxcand<<" nodes="<<nodes-before<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n"<<flush;
 }
}
}
