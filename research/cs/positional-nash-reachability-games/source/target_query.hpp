#pragma once
// Exact target-label feasibility query for one owner block.
// Needs P[p] (edge footprint), n binary decisions, N=2^n profiles.
// No enumeration of all target masks: delete forbidden slots until all
// nonforceability and action-essential witnesses exist.
struct TargetQuery {
  using EMask=uint64_t;
  struct Witness { EMask forbid,need; };
  int n,N,B; EMask allowed;
  vector<EMask> reach;
  vector<vector<Witness>> groups;
  vector<EMask> demands;
  unordered_set<EMask> failed;
  uint64_t nodes=0;
  vector<EMask> close(const uint64_t *P,int K) {
    vector<EMask> r(P,P+N);
    for(int j=0;j<n;j++)if(K>>j&1)for(int p=0;p<N;p++)if(!(p>>j&1))r[p]=r[p^(1<<j)]=r[p]|r[p^(1<<j)];
    for(auto&x:r)x&=allowed;
    return r;
  }
  void add(vector<Witness> g) {
    sort(g.begin(),g.end(),[](auto a,auto b){return tie(a.forbid,a.need)<tie(b.forbid,b.need);});
    g.erase(unique(g.begin(),g.end(),[](auto a,auto b){return a.forbid==b.forbid&&a.need==b.need;}),g.end());
    vector<Witness> out;
    for(auto x:g){
      bool dom=false;for(auto y:g)if((x.forbid!=y.forbid||x.need!=y.need)&&(y.forbid&~x.forbid)==0&&(x.need&~y.need)==0){dom=true;break;}
      if(!dom)out.push_back(x);
    }
    groups.push_back(move(out));
  }
  TargetQuery(const uint64_t *P,int n_,int B_):n(n_),N(1<<n),B(B_) {
    allowed=(EMask(1)<<(2*n))-1;
    for(int j=0;j<n;j++)if(B>>j&1)allowed&=~(EMask(3)<<(2*j));
    reach=close(P,B);
    vector<Witness> g;
    for(int p=0;p<N;p++)if(!(p&B))g.push_back({reach[p],0});
    add(move(g));
    for(int j=0;j<n;j++)if(B>>j&1){
      auto r=close(P,B^(1<<j));
      for(int b=0;b<2;b++){
        vector<Witness> g;
        for(int p=0;p<N;p++)if(!(p&B)){
          EMask a=r[p|(b<<j)],z=r[p|((1-b)<<j)];
          EMask need=a&~z;if(need)g.push_back({z,need});
        }
        add(move(g));
      }
    }
  }
  bool demands_ok(EMask T){for(auto d:demands)if(!(T&d))return false;return true;}
  bool dfs(EMask T,EMask&result){
    ++nodes;
    if(!demands_ok(T)||failed.contains(T))return false;
    vector<EMask> best;
    bool unsat=false;
    for(auto &g:groups){
      bool yes=false;vector<EMask> next;
      for(auto w:g){
        if(w.need&&!(T&w.need))continue;
        EMask t=T&~w.forbid;
        if(t==T){yes=true;break;}
        if(demands_ok(t))next.push_back(t);
      }
      if(yes)continue;
      if(next.empty()){failed.insert(T);return false;}
      sort(next.begin(),next.end());next.erase(unique(next.begin(),next.end()),next.end());
      // A superset branch includes all subsets of a smaller branch.
      vector<EMask> maximal;
      for(auto x:next){bool dom=false;for(auto y:next)if(x!=y&&!(x&~y)){dom=true;break;}if(!dom)maximal.push_back(x);}
      if(!unsat||maximal.size()<best.size()){unsat=true;best=move(maximal);}
      if(best.size()==1)break;
    }
    if(!unsat){result=T;return true;}
    sort(best.begin(),best.end(),[](auto x,auto y){return __builtin_popcountll(x)>__builtin_popcountll(y);});
    for(auto t:best)if(dfs(t,result))return true;
    failed.insert(T);return false;
  }
  bool query(const uint64_t *P,const vector<int>&R,EMask &result){
    EMask T=allowed;demands.clear();failed.clear();
    for(int p:R){T&=~P[p];demands.push_back(reach[p]);}
    return dfs(T,result);
  }
};
