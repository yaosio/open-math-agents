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
#include <queue>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using P=std::array<int,10>;using U=unsigned __int128;
int fact[11];
int rankp(const P&a){
    int r=0;unsigned seen=0;
    for(int i=0;i<10;i++){r+=(a[i]-std::popcount(seen&((1u<<a[i])-1)))*fact[9-i];seen|=1u<<a[i];}return r;
}
P conj(const P&g,const P&s){P p;for(int i=0;i<10;i++)p[g[i]]=g[s[i]];return p;}
P comp(const P&g,const P&s){P p;for(int i=0;i<10;i++)p[i]=g[s[i]];return p;}
U mask(const P&p){U m=0;for(int i=0;i<10;i++)m|=U(1)<<(10*i+p[i]);return m;}
std::string str(const P&p){std::string s;for(int x:p)s+='0'+x;return s;}
int main(int argc,char**argv){
    fact[0]=1;for(int i=1;i<=10;i++)fact[i]=fact[i-1]*i;
    std::ifstream gi(argv[1]);std::string s;std::vector<P>H;
    while(gi>>s){P p;for(int i=0;i<10;i++)p[i]=s[i]-'0';H.push_back(p);}
    int h=H.size();std::vector<int> gid(fact[10],-1); for(int i=0;i<h;i++)gid[rankp(H[i])]=i;
    std::vector<std::vector<uint16_t>>tab(h,std::vector<uint16_t>(h));
    for(int i=0;i<h;i++)for(int j=0;j<h;j++){int q=gid[rankp(comp(H[i],H[j]))];assert(q>=0);tab[i][j]=q;}
    P sigma;std::string anchor=argc>2?argv[2]:"1054327698";
    for(int i=0;i<10;i++)sigma[i]=anchor[i]-'0';
    std::vector<int>C;for(int i=0;i<h;i++)if(conj(H[i],sigma)==sigma)C.push_back(i);
    int cap=std::min(h,9*(int)C.size());
    auto closure=[&](const std::vector<int>&K,int g){
        std::vector<int> gen=K;gen.push_back(g);
        std::vector<int> v=K;std::vector<char> seen(h);for(int i:K)seen[i]=1;
        for(size_t a=0;a<v.size();a++)for(int b:gen){int z=tab[v[a]][b];if(!seen[z]){seen[z]=1;v.push_back(z);if((int)v.size()>cap)return std::vector<int>{};}}
        std::sort(v.begin(),v.end());return v;
    };
    std::vector<std::vector<int>> subs{C};std::set<std::vector<int>> visited{C};
    for(size_t i=0;i<subs.size();i++){
        auto K=subs[i];std::vector<char> marked(h);
        for(int g=0;g<h;g++){if(marked[g])continue;for(int k:K)marked[tab[g][k]]=1;if(std::binary_search(K.begin(),K.end(),g))continue;
            auto L=closure(K,g); if(!L.empty()&&visited.insert(L).second)subs.push_back(L);}
    }
    std::cout<<"group="<<h<<" anchor="<<anchor<<" centralizer="<<C.size()<<" feasible-size overgroups="<<subs.size()<<" cap="<<cap<<"\n";
    U diag=0;for(int i=0;i<10;i++)diag|=U(1)<<(11*i);
    int Kidx=0;for(auto&K:subs){
        auto orbit_mask=[&](const P&p,U forbidden,int maxrows){
            std::vector<int> ranks;U m=0;
            for(int k:K){
                P q=conj(H[k],p);int r=rankp(q);
                if(std::find(ranks.begin(),ranks.end(),r)!=ranks.end())continue;
                ranks.push_back(r);U mq=mask(q);if((mq&(m|forbidden))||((int)ranks.size()>maxrows))return std::pair<U,int>{0,0};m|=mq;
            }
            return std::pair<U,int>{m,(int)ranks.size()};
        };
        auto [anchor_mask,nrows]=orbit_mask(sigma,diag,9);
        std::cout<<"K "<<Kidx++<<" size "<<K.size()<<" anchor orbit rows "<<nrows;
        if(!nrows){std::cout<<" (anchor incompatible)\n";continue;}
        if(nrows==9){std::cout<<" (full block)\n";continue;}
        // Enumerate literal permutations discordant with anchor and identity.
        // This deliberately ignores the additional H-stabilizer containment condition.
        P p;std::iota(p.begin(),p.end(),0);
        int compatible=0;std::map<int,int> hist;std::set<U>masks;
        do {
            U mp=mask(p);if(mp&(diag|anchor_mask))continue;
            auto [m,siz]=orbit_mask(p,diag|anchor_mask,9-nrows);
            if(siz){compatible++;hist[siz]++;masks.insert(m);}
        }while(std::next_permutation(p.begin(),p.end()));
        std::cout<<" candidate permutations "<<compatible<<" distinct masks "<<masks.size()<<" row hist";
        for(auto [x,y]:hist)std::cout<<" "<<x<<":"<<y;
        std::cout<<"\n";
    }
}
