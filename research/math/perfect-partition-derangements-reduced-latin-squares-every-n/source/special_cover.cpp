#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using P=std::array<int,10>;using U=unsigned __int128;
int fact[11];
int rankp(const P&a){
    int r=0;unsigned seen=0;
    for(int i=0;i<10;i++){r+=(a[i]-std::popcount(seen&((1u<<a[i])-1)))*fact[9-i];seen|=1u<<a[i];}return r;
}
P conj(const P&g,const P&s){P p;for(int i=0;i<10;i++)p[g[i]]=g[s[i]];return p;}
P comp(const P&g,const P&s){P p;for(int i=0;i<10;i++)p[i]=g[s[i]];return p;}
P inv(const P&p){P q;for(int i=0;i<10;i++)q[p[i]]=i;return q;}
U mask(const P&p){U m=0;for(int i=0;i<10;i++)m|=U(1)<<(10*i+p[i]);return m;}
std::string str(const P&p){std::string s;for(int x:p)s+='0'+x;return s;}
P unstr(const std::string&s){P p;for(int i=0;i<10;i++)p[i]=s[i]-'0';return p;}
int pop(U x){return std::popcount((uint64_t)x)+std::popcount((uint64_t)(x>>64));}
int lowbit(U x){uint64_t a=x;return a?std::countr_zero(a):64+std::countr_zero((uint64_t)(x>>64));}
struct Hash {size_t operator()(U x)const{uint64_t a=x,b=x>>64;return std::hash<uint64_t>{}(a^(b*0x9e3779b97f4a7c15ULL));}};
struct Orb{P rep;int z;std::vector<int>C;};
struct Candidate{U m;P p;int id,size;};
struct DB {
    std::vector<Candidate>c;
    std::array<std::vector<int>,100>bycell;
    std::unordered_multimap<U,int,Hash>byMask;
    std::vector<std::vector<int>> byId;
    DB(const std::vector<P>&H,const std::vector<int>&K,const std::vector<Orb>&O,const std::vector<int32_t>&ids,std::mt19937_64&rng){
       byId.resize(O.size());
       std::vector<bool>seen(fact[10]);
       P p;std::iota(p.begin(),p.end(),0);int r=0;
       do {
          int id=ids[r];if(id>=0&&!seen[r]&&K.size()%O[id].z==0&&K.size()/O[id].z<=9){
             int expected=K.size()/O[id].z,cnt=0;U m=0;bool ok=true;
             for(int j:K){P q=conj(H[j],p);int qr=rankp(q);if(seen[qr])continue;seen[qr]=true;cnt++;U qm=mask(q);if(qm&m)ok=false;m|=qm;}
             if(ok&&cnt==expected){
                int ix=c.size();c.push_back({m,p,id,cnt});byId[id].push_back(ix);byMask.emplace(m,ix);
                for(U z=m;z;z&=(z-1))bycell[lowbit(z)].push_back(ix);
             }
          }
          r++;
       }while(std::next_permutation(p.begin(),p.end()));
       for(auto&l:bycell)std::shuffle(l.begin(),l.end(),rng);
       std::cout<<"K size "<<K.size()<<" candidates "<<c.size()<<std::endl;
    }
};
struct Search{
    DB&db;const std::vector<Orb>&O;std::vector<char>&used;U full;
    long long nodes,cap;std::vector<int> chosen;
    bool dfs(U rest){
        if(!rest)return true;if(++nodes>cap)return false;
        auto [a,b]=db.byMask.equal_range(rest);
        for(auto i=a;i!=b;i++){int ix=i->second,id=db.c[ix].id;if(!used[id]){chosen.push_back(ix);used[id]=1;return true;}}
        // Select cell with smallest static candidate pool; fixed-point cells are restrictive.
        int cell=-1;size_t mn=SIZE_MAX;for(U z=rest;z;z&=z-1){int t=lowbit(z);if(db.bycell[t].size()<mn){mn=db.bycell[t].size();cell=t;}}
        if(cell<0)return false;
        for(int ix:db.bycell[cell]){
            auto&v=db.c[ix];if(used[v.id]||(v.m&rest)!=v.m)continue;
            // Do not branch to partial last rows unless completion remains possible.
            used[v.id]=1;chosen.push_back(ix);
            if(dfs(rest^v.m))return true;
            chosen.pop_back();used[v.id]=0;
            if(nodes>cap)return false;
        }return false;
    }
};
int main(int argc,char**argv){
    // H, rep metadata, id map, reserved-block file (one line of nine perms per block),
    // output file, seed and optional centralizer filter.
    fact[0]=1;for(int i=1;i<=10;i++)fact[i]=fact[i-1]*i;
    std::ifstream gi(argv[1]);std::string s;std::vector<P>H;while(gi>>s)H.push_back(unstr(s));
    int h=H.size();std::vector<int>gid(fact[10],-1);for(int i=0;i<h;i++)gid[rankp(H[i])]=i;
    std::vector<int>ii(h);for(int i=0;i<h;i++)ii[i]=gid[rankp(inv(H[i]))];
    std::vector<std::vector<uint16_t>>tab(h,std::vector<uint16_t>(h));
    for(int i=0;i<h;i++)for(int j=0;j<h;j++){int q=gid[rankp(comp(H[i],H[j]))];assert(q>=0);tab[i][j]=q;}
    std::vector<Orb>O;std::ifstream ro(argv[2]);int id,size,z;while(ro>>id>>s>>size>>z){
        Orb o{unstr(s),z,{}};for(int i=0;i<z;i++){int t;ro>>t;o.C.push_back(t);}O.push_back(o);assert((int)O.size()==id+1);}
    std::vector<int32_t>ids(fact[10]);std::ifstream io(argv[3],std::ios::binary);io.read((char*)ids.data(),ids.size()*4);
    std::vector<char>used(O.size());std::ofstream out(argv[5]);std::ifstream pre(argv[4]);std::string line;
    // Validate reserve blocks and mark their full H orbit types.
    while(std::getline(pre,line)){if(line.empty()||line[0]=='#')continue;std::istringstream in(line);std::vector<P>rows;while(in>>s)rows.push_back(unstr(s));assert(rows.size()==9);std::set<int>covered;U m=0;
        for(auto&p:rows){U q=mask(p);assert(!(q&m));m|=q;int i=ids[rankp(p)];assert(i>=0);covered.insert(i);}
        for(int i:covered){assert(!used[i]);used[i]=1;}
        out<<line<<"\n";
    }
    std::mt19937_64 rng(argc>6?std::stoull(argv[6]):1);
    int filter=argc>7?std::stoi(argv[7]):0;
    std::map<std::vector<int>,std::vector<int>> groups;
    for(int i=0;i<(int)O.size();i++)if(!used[i]&&O[i].z>1&&(filter==0||filter==O[i].z)){
        std::vector<int>best;for(int g=0;g<h;g++){std::vector<int>q;for(int j:O[i].C)q.push_back(tab[tab[g][j]][ii[g]]);std::sort(q.begin(),q.end());if(best.empty()||q<best)best=q;}
        groups[best].push_back(i);
    }
    std::vector<std::pair<std::vector<int>,std::vector<int>>> tasks(groups.begin(),groups.end());
    std::sort(tasks.begin(),tasks.end(),[](auto&a,auto&b){return a.first.size()>b.first.size();});
    U full=0;for(int a=0;a<10;a++)for(int b=0;b<10;b++)if(a!=b)full|=U(1)<<(10*a+b);
    for(auto&[K,anchors]:tasks){
        std::cout<<"K canonical first "<<(K.size()>1?K[1]:0)<<" size "<<K.size()<<" anchor count "<<anchors.size()<<std::endl;
        DB db(H,K,O,ids,rng);
        for(int ai:anchors){
            if(used[ai])continue;
            auto options=db.byId[ai];std::shuffle(options.begin(),options.end(),rng);bool ok=false;
            for(int anchor:options){
                assert(db.c[anchor].size==1);
                Search search{db,O,used,full,0,250000,{}};
                used[ai]=1;search.chosen.push_back(anchor);
                if(search.dfs(full^db.c[anchor].m)){
                    std::set<P>rows;for(int ix:search.chosen)for(int j:K)rows.insert(conj(H[j],db.c[ix].p));assert(rows.size()==9);
                    for(auto&p:rows)out<<str(p)<<" ";out<<"\n";out.flush();
                    std::cout<<"anchor "<<ai<<" solved nodes "<<search.nodes<<" H-orbit ids";
                    for(int ix:search.chosen)std::cout<<" "<<db.c[ix].id;std::cout<<std::endl;
                    ok=true;break;
                }
                used[ai]=0;
            }
            if(!ok)std::cout<<"anchor "<<ai<<" FAILED under C stabilizer"<<std::endl;
        }
    }
    std::map<int,int>remain;for(int i=0;i<(int)O.size();i++)if(!used[i])remain[O[i].z]++;
    std::cout<<"remaining";for(auto [z,c]:remain)std::cout<<" "<<z<<":"<<c;std::cout<<std::endl;
}
