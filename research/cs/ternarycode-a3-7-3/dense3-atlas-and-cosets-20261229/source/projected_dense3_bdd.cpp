// Exact bottom-up binary decision diagram of all liftable masks.
// Each row: node-id, bit index, low child, high child, root last.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;using W=uint64_t;
int main(int argc,char**argv){ifstream in(argv[1],ios::binary);vector<W>A(1u<<21);in.read((char*)A.data(),A.size()*8);if(!in)throw runtime_error("input");
 vector<U> cur(1u<<26);for(U i=0;i<cur.size();i++){unsigned j=2*i;unsigned a=(A[j>>6]>>(j&63))&3;cur[i]=a==0?0:a==3?1:a==1?2:3;}A.clear();A.shrink_to_fit();
 ofstream out(argv[2]);out<<"2 0 1 0\n3 0 0 1\n";U id=4;
 for(int k=1;k<27;k++){unordered_map<W,U> d;size_t n=cur.size()/2;for(size_t i=0;i<n;i++){U a=cur[2*i],b=cur[2*i+1];if(a==b){cur[i]=a;continue;}W key=(W(a)<<32)|b;auto[it,newone]=d.emplace(key,id);if(newone){out<<id<<" "<<k<<" "<<a<<" "<<b<<"\n";id++;}cur[i]=it->second;}cur.resize(n);cerr<<k<<" "<<d.size()<<" total "<<id<<"\n";}
 assert(cur.size()==1);out<<"ROOT "<<cur[0]<<"\n";
}
