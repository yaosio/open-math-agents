// Search only actual de Bruijn cycles: successor permutations within each tail,
// and cycle-preserving triple swaps or two crossing swaps. Heuristic only.
#include <bits/stdc++.h>
using namespace std;
int k,n,N,H; mt19937 rng(710203);
vector<int> F,p,pos,ord,head;
double weights[190];
struct Score {int excess=0,press=0,mx=0;array<unsigned char,190>bad{};double energy()const{double e=0;int z=0;for(int a=0;a<k;a++)for(int b=a+1;b<k;b++,z++)e+=weights[z]*bad[z]*bad[z];return e*20+press*0.15;}};
Score eval(const vector<int>&q,vector<int>&rank,vector<int>&order){
    int c[20][20]={},lo[20][20]={},hi[20][20]={},lc[20][20]={},hc[20][20]={};
    int v=0;
    for(int t=0;t<N;t++){
        if(t&&v==0)return {1000000,0,1000000};
        rank[v]=t;order[t]=v;int a=head[v];
        for(int b=0;b<k;b++)if(a!=b){
            int x=min(a,b),y=max(a,b);int z=(c[x][y]+=a==x?1:-1);
            if(z<lo[x][y])lo[x][y]=z,lc[x][y]=1;else if(z==lo[x][y])lc[x][y]++;
            if(z>hi[x][y])hi[x][y]=z,hc[x][y]=1;else if(z==hi[x][y])hc[x][y]++;
        }
        v=q[v];
    }
    if(v!=0)return {1000000,0,1000000};
    Score res;int zz=0;
    for(int a=0;a<k;a++)for(int b=a+1;b<k;b++,zz++){
        int w=hi[a][b]-lo[a][b];res.mx=max(res.mx,w);if(w>n){res.bad[zz]=w-n;res.excess+=(w-n)*(w-n);res.press+=min(lc[a][b],hc[a][b])*(w-n);}
    }
    return res;
}
vector<int> init(){
    vector<int> oid(N,-1);vector<vector<int>> O;
    for(int s=0;s<N;s++)if(oid[s]<0){
        int v=s;vector<int>o;
        do{oid[v]=O.size();o.push_back(v);v=F[v];}while(v!=s);
        O.push_back(o);
    }
    vector<int> d(N,-1),q=F,queue;
    for(int x:O[0])d[x]=0,queue.push_back(x);
    for(int a=0;a<(int)queue.size();a++){
        int u=queue[a],v=(d[u]+k-1)%k*H+u%H;
        if(d[v]>=0)continue;
        if(q[u]!=F[u])abort();
        int e=(head[u]+1)%k;
        for(int x:O[oid[v]])d[x]=e,queue.push_back(x);
        swap(q[u],q[v]);
    }
    if(queue.size()!=N)abort();
    return q;
}
int main(int argc,char**argv){
    n=argc>1?atoi(argv[1]):3;k=argc>2?atoi(argv[2]):7;
    int seconds=argc>3?atoi(argv[3]):60;
    int seed=argc>4?atoi(argv[4]):710203;rng.seed(seed);
    N=1;for(int i=0;i<n;i++)N*=k;H=N/k;
    F.resize(N);p.resize(N);pos.resize(N);ord.resize(N);head.resize(N);
    for(int i=0;i<N;i++)head[i]=i/H,F[i]=(i%H)*k+(i/H+1)%k;
    for(double &v:weights)v=1; p=init();auto s=eval(p,pos,ord);vector<int>best=p,br(N),bo(N);
    Score bs=s;auto tr=chrono::steady_clock::now();
    auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-tr).count();};
    auto save=[&](){ofstream f("db-cycle-guided-"+to_string(n)+"-"+to_string(k)+"-"+to_string(seed)+".json");f<<"[";int v=0;for(int i=0;i<N;i++){if(i)f<<",";f<<head[v];v=best[v];}f<<"]\n";};
    cerr<<"start excess "<<s.excess<<" pressure "<<s.press<<" max "<<s.mx<<"\n";save();
    long long total=0,accept=0,valid=0,last=0;int restart=0;
    uniform_real_distribution<double> U(0,1);
    while(elapsed()<seconds && bs.excess){
        total++;
        int a,b,c,d;
        bool triple=(rng()%100)<65;
        if(triple){
            int tail=rng()%H;
            a=int(rng()%k)*H+tail;
            do b=int(rng()%k)*H+tail;while(b==a);
            do c=int(rng()%k)*H+tail;while(c==a||c==b);
            array<int,3>x{a,b,c};sort(x.begin(),x.end(),[&](int u,int v){return pos[u]<pos[v];});
            a=x[0];b=x[1];c=x[2];int t=p[a];p[a]=p[b];p[b]=p[c];p[c]=t;
        }else{
            int t1=rng()%H,t2=rng()%H;
            a=int(rng()%k)*H+t1;do b=int(rng()%k)*H+t1;while(b==a);
            c=int(rng()%k)*H+t2;do d=int(rng()%k)*H+t2;while(d==c);
            if(a==c||a==d||b==c||b==d)continue;
            int l=min(pos[a],pos[b]),r=max(pos[a],pos[b]);
            if((l<pos[c]&&pos[c]<r)==(l<pos[d]&&pos[d]<r))continue;
            swap(p[a],p[b]);swap(p[c],p[d]);
        }
        auto ns=eval(p,br,bo);if(ns.excess>=1000000)abort();valid++;
        // Alternating exploitation and moderate temperature annealing.
        double phase=(total%200000)/200000.0,T=0.18+7.0*pow(1-phase,3);
        if(ns.energy()<=s.energy() || U(rng)<exp((s.energy()-ns.energy())/T)){
            s=ns;pos.swap(br);ord.swap(bo);accept++;
            if(make_pair(s.excess,s.press)<make_pair(bs.excess,bs.press)){
                bs=s;best=p;last=total;save();cerr<<"best "<<bs.excess<<" pressure "<<bs.press<<" max "<<bs.mx<<" trials "<<total<<" valid "<<valid<<" seconds "<<elapsed()<<"\n";
            }
        }else if(triple){int t=p[c];p[c]=p[b];p[b]=p[a];p[a]=t;}else{swap(p[a],p[b]);swap(p[c],p[d]);}
        if(total%120000==0){
            // Penalize current stubborn bad pairs, but keep the saved best
            // measured in the original, unweighted objective.
            for(int z=0;z<k*(k-1)/2;z++)if(s.bad[z])weights[z]+=0.35;
            double mn=*min_element(weights,weights+k*(k-1)/2);
            if(mn>1.7)for(int z=0;z<k*(k-1)/2;z++)weights[z]/=mn;
            for(int z=0;z<k*(k-1)/2;z++)weights[z]=min(weights[z],4.0);
        }
        if(total-last>700000 && total%240000==0){
            if(restart%3==2){for(double &v:weights)v=1;p=best;}
            else { // no reset: weighting steers to a different neighborhood
                for(int z=0;z<k*(k-1)/2;z++)if(s.bad[z])weights[z]+=0.5;
            }
            s=eval(p,pos,ord);last=total;restart++;
        }
    }
    cerr<<"final best "<<bs.excess<<" press "<<bs.press<<" max "<<bs.mx<<" trials "<<total<<" valid "<<valid<<" accept "<<accept<<" restarts "<<restart<<" time "<<elapsed()<<"\n";
}
