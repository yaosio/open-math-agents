#define main anneal_main
#include "db_cycle_tail.cpp"
#undef main
// Exact local search across two selected tail classes. Segments are arcs
// between the selected tail classes. Every compatible Euler ordering of segments
// preserves the de Bruijn cycle; prefix-excess is a monotone lower bound.
struct TwoStats{long long nodes=0,prune=0,leaves=0,disconnect=0,equalprune=0,dominance=0,rootMatching=0,liveDegree=0,adjPrune=0,supportedRemoved=0,forcedCycle=0,arcCuts=0,capped=0;};
struct Seg{int a,b,from,to;vector<Prof> v;};
vector<pair<int,int>> badArcs;
void collect_arcs(const vector<int>&order){
    badArcs.clear();
    for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){
        for(int s=0;s<N;s++){
            int d=0;
            for(int len=1;len<=N;len++){
                int x=head[order[(s+len-1)%N]];d+=(x==a)-(x==b);
                if(abs(d)>n){badArcs.emplace_back(s,len-1);break;}
            }
        }
    }
}
bool multi_search(vector<int>&q,vector<int>&rank,vector<int>&order,Score&score,const vector<int>&tails,int cap,TwoStats&stats){
    int G=tails.size(),K=k*G,P=k*(k-1)/2;
    if(K>60)abort();
    vector<pair<int,int>> pairs;for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)pairs.emplace_back(a,b);
    vector<int>cuts;
    for(int h:tails)for(int a=0;a<k;a++)cuts.push_back(a*H+h);
    sort(cuts.begin(),cuts.end(),[&](int a,int b){return rank[a]<rank[b];});
    auto type=[&](int s){return find(tails.begin(),tails.end(),s%H)-tails.begin();};
    vector<Seg>seg;
    for(int g=0;g<K;g++){
        int a=cuts[g],b=cuts[(g+1)%K];Seg S{a,b,int(type(a)),int(type(b)),vector<Prof>(P)};
        int v=q[a];
        while(true){
            int x=head[v];
            for(int z=0;z<P;z++){auto[u,y]=pairs[z];if(x!=u&&x!=y)continue;
                auto &p=S.v[z];p.sum+=x==u?1:-1;
                if(!p.lc||p.sum<p.lo)p.lo=p.sum,p.lc=1;else if(p.sum==p.lo)p.lc++;
                if(!p.hc||p.sum>p.hi)p.hi=p.sum,p.hc=1;else if(p.sum==p.hi)p.hc++;
            }
            if(v==b)break;v=q[v];
        }seg.push_back(move(S));
    }
    for(auto &S:seg)for(auto &z:S.v){int l=min(0,z.lo),u=max(0,z.hi);if(u-l>n){stats.prune++;return false;}}
    vector<uint64_t>from(G),to(G);for(int j=0;j<K;j++){from[seg[j].from]|=1ULL<<j;to[seg[j].to]|=1ULL<<j;}
    uint64_t all=(1ULL<<K)-1;
    // Each original violating interval must contain an ACTUALLY changed
    // successor (not merely a selected tail). A segment end j is unchanged
    // iff followed by segment (j+1)%K. Restrict original interval requirements
    // to the selected segment endpoints; retain only inclusion-minimal masks.
    vector<uint64_t> req;
    for(auto [start,len]:badArcs){
        uint64_t m=0;
        for(int j=0;j<K;j++){int x=rank[seg[j].b];if((x-start+N)%N<len)m|=1ULL<<j;}
        if(!m){stats.arcCuts++;return false;}
        bool redundant=false;
        for(auto q:req)if((q&m)==q){redundant=true;break;}
        if(!redundant){req.erase(remove_if(req.begin(),req.end(),[&](uint64_t q){return (q&m)==m;}),req.end());req.push_back(m);}
    }

    // Adjacent segments are contiguous strings in every rearranged cycle.
    // Reject any pair whose internal discrepancy exceeds n. A Hamiltonian
    // ordering then requires a perfect matching in this directed graph.
    vector<uint64_t>adj(K),pred(K);
    auto joins=[&](int a,int b){
        if(a==b||seg[a].to!=seg[b].from)return false;
        for(int z=0;z<P;z++){
            auto &x=seg[a].v[z],&y=seg[b].v[z];
            int lo=min(min(0,x.lo),x.sum+min(0,y.lo));
            int hi=max(max(0,x.hi),x.sum+max(0,y.hi));
            if(hi-lo>n)return false;
        }
        return true;
    };
    for(int a=0;a<K;a++)for(int b=0;b<K;b++)if(joins(a,b)){adj[a]|=1ULL<<b;pred[b]|=1ULL<<a;}
    auto match=[&](uint64_t rows,uint64_t cols){
        vector<int>mate(K,-1);
        function<bool(int,uint64_t&)>augment=[&](int a,uint64_t &used){
            uint64_t v=adj[a]&cols&~used;
            while(v){int b=__builtin_ctzll(v);v&=v-1;used|=1ULL<<b;
                if(mate[b]<0||augment(mate[b],used)){mate[b]=a;return true;}}
            return false;
        };
        // Small-degree rows first.
        vector<int>rs;while(rows){int a=__builtin_ctzll(rows);rows&=rows-1;rs.push_back(a);}
        sort(rs.begin(),rs.end(),[&](int a,int b){return __builtin_popcountll(adj[a]&cols)<__builtin_popcountll(adj[b]&cols);});
        for(int a:rs){uint64_t used=0;if(!augment(a,used))return false;}
        return true;
    };
    // Root exact matching support and forced-chain propagation.
    // An allowed edge belongs to some perfect matching iff it is matched or
    // its alternating directed row edge lies in an SCC.
    auto rootSupport=[&](){
        vector<int>mate(K,-1);
        function<bool(int,uint64_t&)>augment=[&](int a,uint64_t &used){
            uint64_t v=adj[a]&~used;
            while(v){int b=__builtin_ctzll(v);v&=v-1;used|=1ULL<<b;
                if(mate[b]<0||augment(mate[b],used)){mate[b]=a;return true;}}
            return false;
        };
        for(int a=0;a<K;a++){uint64_t seen=0;if(!augment(a,seen))return false;}
        vector<uint64_t>R(K);
        for(int a=0;a<K;a++){uint64_t v=adj[a];R[a]|=1ULL<<a;
            while(v){int b=__builtin_ctzll(v);v&=v-1;R[a]|=1ULL<<mate[b];}}
        for(int j=0;j<K;j++)for(int a=0;a<K;a++)if(R[a]>>j&1)R[a]|=R[j];
        for(int a=0;a<K;a++){uint64_t v=adj[a];while(v){int b=__builtin_ctzll(v);v&=v-1;
            if(!(R[mate[b]]>>a&1)){adj[a]&=~(1ULL<<b);pred[b]&=~(1ULL<<a);stats.supportedRemoved++;}}}
        // Every root matching edge that has become the only option is forced.
        // A smaller forced cycle prevents a single Hamiltonian ordering.
        for(int a=0;a<K;a++)if(__builtin_popcountll(adj[a])==1){
            int v=a,len=0;uint64_t seen=0;
            while(__builtin_popcountll(adj[v])==1&&!(seen>>v&1)){seen|=1ULL<<v;len++;v=__builtin_ctzll(adj[v]);}
            if((seen>>v&1)&&len<K){stats.forcedCycle++;return false;}
        }
        return true;
    };
    if(!rootSupport()){stats.rootMatching++;return false;}


    // exact profile equivalence (including endpoint types)
    vector<uint64_t>same(K);for(int j=0;j<K;j++)for(int l=1;l<j;l++)
      if(seg[j].from==seg[l].from&&seg[j].to==seg[l].to&&memcmp(seg[j].v.data(),seg[l].v.data(),P*sizeof(Prof))==0)same[j]|=1ULL<<l;
    vector<int>perm{0},bestperm;Score best=score;long long nodes=0;bool capped=false;
    auto add=[&](const vector<Prof>&cur,int j){vector<Prof>out=cur;
        for(int z=0;z<P;z++){auto&a=out[z];auto&b=seg[j].v[z];
            if(b.lc){int l=a.sum+b.lo;if(l<a.lo)a.lo=l,a.lc=b.lc;else if(l==a.lo)a.lc+=b.lc;}
            if(b.hc){int u=a.sum+b.hi;if(u>a.hi)a.hi=u,a.hc=b.hc;else if(u==a.hi)a.hc+=b.hc;}
            a.sum+=b.sum;
        }return out;
    };
    // if all remaining types are not connected to current type, cannot finish.
    auto connected=[&](uint64_t remain,int t){
        uint64_t seen=1ULL<<t,old=0;
        while(seen!=old){old=seen;for(int a=0;a<G;a++)if(seen>>a&1)
            for(int b=0;b<G;b++)if((from[a]&to[b]&remain)||(to[a]&from[b]&remain))seen|=1ULL<<b;}
        for(int a=0;a<G;a++)if(!(seen>>a&1)&&((from[a]|to[a])&remain))return false;
        return true;
    };
    // For a fixed used-set and current tail, the running sum is fixed.
    // A previously explored prefix with a contained range dominates; if an
    // extreme is equal, its occurrence count must also be no larger. This
    // guarantees dominance both in the final excess and tie-break pressure.
    unordered_map<uint64_t, vector<vector<Prof>>> memo;
    auto dom=[&](const vector<Prof>&a,const vector<Prof>&b){
        for(int z=0;z<P;z++){
            if(a[z].lo<b[z].lo || a[z].hi>b[z].hi)return false;
            if(a[z].lo==b[z].lo&&a[z].lc>b[z].lc)return false;
            if(a[z].hi==b[z].hi&&a[z].hc>b[z].hc)return false;
        }
        return true;
    };
    function<void(uint64_t,int,uint64_t,const vector<Prof>&)>dfs=[&](uint64_t used,int t,uint64_t changed,const vector<Prof>&cur){
        if(capped||!best.excess)return;if(++nodes>cap){capped=true;return;}stats.nodes++;
        int e=0,pr=0,mx=0;
        for(auto&a:cur){int w=a.hi-a.lo;mx=max(mx,w);if(w>n){e+=(w-n)*(w-n);pr+=min(a.lc,a.hc)*(w-n);}}
        if(e>0){stats.prune++;return;}
        int prev=perm.back();
        uint64_t assigned=used&~(1ULL<<prev);
        bool forceChange=false;
        if(used==all){
            uint64_t finalChanged=changed;
            if((prev+1)%K!=0)finalChanged|=1ULL<<prev;
            for(auto m:req)if(!(m&finalChanged)){stats.arcCuts++;return;}
        } else {
            for(auto m:req)if(!(m&changed)){
                uint64_t left=m&~assigned;
                if(!left){stats.arcCuts++;return;}
                if(left==(1ULL<<prev))forceChange=true;
            }
        }
        if(used==all){stats.leaves++;if(t==seg[0].from&&make_pair(e,pr)<make_pair(best.excess,best.press)){best={e,pr,mx};bestperm=perm;}return;}
        if(false){
            uint64_t key=used*K+perm.back();
            auto &v=memo[key];
            for(const auto &a:v)if(dom(a,cur)){stats.dominance++;return;}
            v.erase(remove_if(v.begin(),v.end(),[&](const auto&a){return dom(cur,a);}),v.end());
            // A bounded cache only sacrifices potential pruning, not soundness.
            if(v.size()<8)v.push_back(cur);
        }
        uint64_t remain=all^used;
        if(!connected(remain,t)){stats.disconnect++;return;}
        int last=perm.back();
        uint64_t rows=remain|(1ULL<<last),cols=remain|1ULL;
        // no incomplete subpath may become dead-ended
        uint64_t rr=rows,cc=cols;bool dead=false;
        while(rr){int a=__builtin_ctzll(rr);rr&=rr-1;if(!(adj[a]&cols)){dead=true;break;}}
        while(!dead&&cc){int b=__builtin_ctzll(cc);cc&=cc-1;if(!(pred[b]&rows)){dead=true;break;}}
        if(dead){stats.liveDegree++;return;}
        if(__builtin_popcountll(used)%4==0&&!match(rows,cols)){stats.rootMatching++;return;}
        uint64_t avail=from[t]&remain&adj[last];
        if(forceChange)avail&=~(1ULL<<((prev+1)%K));
        while(avail){int j=__builtin_ctzll(avail);avail&=avail-1;
            if(same[j]&remain){stats.equalprune++;continue;}
            perm.push_back(j);auto next=add(cur,j);dfs(used|1ULL<<j,seg[j].to,changed|((j!=(prev+1)%K)?(1ULL<<prev):0),next);perm.pop_back();if(capped||!best.excess)return;
        }
    };
    dfs(1,seg[0].to,0,add(vector<Prof>(P),0));if(capped)stats.capped++;
    if(!bestperm.empty()){
        vector<int>r=q;for(int j=0;j<K;j++)r[seg[bestperm[j]].b]=q[seg[bestperm[(j+1)%K]].a];
        q=move(r);auto actual=eval(q,rank,order);
        if(actual.excess!=best.excess||actual.press!=best.press){cerr<<"bad profile\n";abort();}
        score=actual;return true;
    }
    return false;
}
int main(int argc,char**argv){
    n=argc>6?atoi(argv[6]):3;k=argc>1?atoi(argv[1]):7;int cap=argc>2?atoi(argv[2]):200000;
    int rounds=argc>3?atoi(argv[3]):10;int seed=argc>4?atoi(argv[4]):710203;rng.seed(seed);
    string path=argc>5?argv[5]:"db-cycle-3-"+to_string(k)+"-"+to_string(seed)+".json";
    N=1;for(int j=0;j<n;j++)N*=k;H=N/k;head.resize(N);F.resize(N);pos.resize(N);ord.resize(N);p.resize(N);
    for(int i=0;i<N;i++)head[i]=i/H,F[i]=(i%H)*k+(i/H+1)%k;
    ifstream f(path);string s((istreambuf_iterator<char>(f)),{});vector<int>w;int v=0;bool in=false;
    for(char c:s){if(isdigit(c))v=v*10+c-'0',in=true;else if(in)w.push_back(v),v=0,in=false;}if(in)w.push_back(v);
    if(w.size()!=N){cerr<<"need valid input word\n";return 2;}
    vector<int>states(N),seen(N);for(int i=0;i<N;i++){int z=0;for(int j=0;j<n;j++)z=k*z+w[(i+j)%N];states[i]=z;assert(!seen[z]++);}
    for(int i=0;i<N;i++)p[states[i]]=states[(i+1)%N];
    auto score=eval(p,pos,ord);collect_arcs(ord);cerr<<"start "<<score.excess<<" "<<score.press<<"\n";
    auto tr=chrono::steady_clock::now();auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-tr).count();};
    int G=argc>3?atoi(argv[3]):3;
    string infile="db-cycle-cutsets-"+to_string(n)+"-"+to_string(k)+"-"+to_string(G)+".json";
    ifstream fi(infile);string st((istreambuf_iterator<char>(fi)),{});vector<vector<int>>families;vector<int>tmp;int value=0;bool inside=false;
    for(char c:st){
        if(isdigit(c)){value=value*10+c-'0';inside=true;}
        else if(inside){tmp.push_back(value);inside=false;value=0;if(tmp.size()==G){families.push_back(tmp);tmp.clear();}}
    }
    shuffle(families.begin(),families.end(),rng);TwoStats ts;int cases=0,improved=0;
    for(auto &cut:families){
        cases++;if(multi_search(p,pos,ord,score,cut,cap,ts)){
            improved++;cerr<<"SUCCESS tails ";for(auto a:cut)cerr<<a<<",";cerr<<" "<<score.excess<<" "<<score.press<<" cases "<<cases<<" nodes "<<ts.nodes<<" secs "<<elapsed()<<"\n";
            ofstream out("db-cycle-cutsolve-"+to_string(n)+"-"+to_string(k)+".json");out<<"[";int v=0;for(int i=0;i<N;i++){if(i)out<<",";out<<head[v];v=p[v];}out<<"]\n";
            if(!score.excess)break;
        }
        if(cases%1000==0)cerr<<"progress "<<cases<<"/"<<families.size()<<" nodes "<<ts.nodes<<" capped "<<ts.capped<<" seconds "<<elapsed()<<"\n";
    }
    cerr<<"target cases "<<cases<<"/"<<families.size()<<" imp "<<improved<<" nodes "<<ts.nodes<<" rangePrune "<<ts.prune<<" disconnected "<<ts.disconnect<<" equal "<<ts.equalprune<<" dominance "<<ts.dominance<<" HallCuts "<<ts.rootMatching<<" supportedRemoved "<<ts.supportedRemoved<<" forcedCycles "<<ts.forcedCycle<<" degCuts "<<ts.liveDegree<<" arcCuts "<<ts.arcCuts<<" leaves "<<ts.leaves<<" capped "<<ts.capped<<" final "<<score.excess<<" "<<score.press<<" time "<<elapsed()<<"\n";
}
