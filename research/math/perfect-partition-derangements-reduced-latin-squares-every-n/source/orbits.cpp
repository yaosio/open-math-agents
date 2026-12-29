#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using P=std::array<int,10>;
int fact[11];
int rankp(const P&a){
    int r=0; unsigned seen=0;
    for(int i=0;i<10;i++){r+=(a[i]-std::popcount(seen&((1u<<a[i])-1)))*fact[9-i];seen|=1u<<a[i];}
    return r;
}
P conj(const P& g,const P& s){P p;for(int i=0;i<10;i++)p[g[i]]=g[s[i]];return p;}
std::string str(const P&p){std::string s;for(int x:p)s+='0'+x;return s;}
int main(int argc,char**argv){
    fact[0]=1;for(int i=1;i<=10;i++)fact[i]=fact[i-1]*i;
    std::ifstream gi(argv[1]);std::string s;std::vector<P>H;
    while(gi>>s){assert(s.size()==10);P p;for(int i=0;i<10;i++)p[i]=s[i]-'0';H.push_back(p);}
    assert(H.size()==1440 || H.size()==720 || H.size()==360);
    std::vector<int32_t> ids(fact[10],-1); std::ofstream ro(argv[2]);
    P p;std::iota(p.begin(),p.end(),0);int ri=0,idx=0,total=0;std::map<int,int> hist;
    do {
        bool d=true;for(int i=0;i<10;i++)if(p[i]==i){d=false;break;}
        if(d && ids[ri]<0){
            std::vector<int> st;int cnt=0;
            for(int j=0;j<(int)H.size();j++){
                P q=conj(H[j],p);int r=rankp(q);
                if(q==p)st.push_back(j);
                if(ids[r]<0){ids[r]=idx;cnt++;}
                else assert(ids[r]==idx);
            }
            assert(cnt*(int)st.size()==(int)H.size());hist[st.size()]++;
            ro<<idx<<" "<<str(p)<<" "<<cnt<<" "<<st.size();
            for(int j:st)ro<<" "<<j;ro<<"\n";
            total+=cnt;idx++;
        }
        ri++;
    }while(std::next_permutation(p.begin(),p.end()));
    assert(total==1334961 && ri==3628800);
    std::ofstream io(argv[3],std::ios::binary);io.write((char*)ids.data(),ids.size()*sizeof(int32_t));
    std::cout<<"orbits="<<idx<<" derangements="<<total<<" stabilizer histogram:";
    for(auto [k,v]:hist)std::cout<<" "<<k<<":"<<v;std::cout<<"\n";
}
