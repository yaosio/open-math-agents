#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int Y[25],X[25],M,dim,need,q,F1;U rows[25],difference[25],basebit;vector<int>freev;
vector<pair<U,int>>bucket[1024];int P[50],sg[50];U chars[1024];int scorebest;U bitsbest;U active[1024],negative[1024];int fixedw[1024];struct Term{U mask;int weight;};vector<Term>terms[1024];int cbase[1024];long long nodes,valid,survivors,capmodels;
vector<int>order;int outlimit,profile;
int pc(U x){return __builtin_popcountll(x);}
bool add(U r){U z=r&((1ULL<<25)-1);while(z){int k=63-__builtin_clzll(z);if(rows[k])r^=rows[k],z=r&((1ULL<<25)-1);else{rows[k]=r;return true;}}return !(r>>25);}
U complete(U r){for(int i=0;i<25;i++)if(rows[i]&&((pc(rows[i]&r)&1)!=int(rows[i]>>25&1)))r^=1ULL<<i;return r;}
int score(U b,int cap){int s=0;for(int d:order){int a=cbase[d];for(auto [m,v]:terms[d])a+=v*(pc(m&b)&1);int z=bucket[d].size()-a;s+=max(0,need-a)+max(0,need-(d==0)-z);if(s>=cap)return s;}
 for(int u=0;u<M;u++){int w=2*(pc(active[u])-2*pc((b^negative[u])&active[u]))+fixedw[u];if(abs(w)>18)s+=(abs(w)-18)/2;if(s>=cap)return s;}return s;}
void out(const char*tag,U b){cout<<tag<<" "<<profile<<" score "<<scorebest<<" free "<<freev.size()<<" nodes "<<nodes<<" ";for(int i=0;i<24;i++)cout<<Y[i]<<":"<<(X[i]|(int(b>>i&1)<<dim))<<",";cout<<endl;}
void rec(int i,U b){if(i==(int)freev.size()){nodes++;int s=score(b,max(1,scorebest));if(s<scorebest){scorebest=s;bitsbest=b;}if(s==0){survivors++;if(survivors<=outlimit)out("LIFT",b);}return;}rec(i+1,b);rec(i+1,b^difference[i]);}
int main(int argc,char**argv){dim=atoi(argv[1]);q=atoi(argv[argc-2]);F1=atoi(argv[argc-1]);int full=dim+q;M=1<<full;need=1<<(9-full);outlimit=atoi(argv[2]);profile=0;int incons=0,invalid=0,capped=0;long long total=0,lifts=0;int core=atoi(argv[3]);int base[16];for(int i=0;i<core;i++)base[i]=atoi(argv[4+i]);
 while(cin>>Y[0]>>X[0]){for(int i=1;i<24;i++)cin>>Y[i]>>X[i];for(int i=0;i<M;i++)bucket[i].clear();fill(rows,rows+25,0);
 for(int i=0;i<48;i++){int j=i/2;int x=X[j]^((i&1)?Y[j]:0);P[i]=Y[j]|((x&((1<<dim)-1))<<q);sg[i]=(i&1)?(Y[j]>>dim&1):0;}P[48]=0;sg[48]=0;P[49]=F1|(F1==0&&dim>0?1<<q:0);sg[49]=(F1==0&&dim==0);
 for(int i=0;i<50;i++)for(int j=0;j<i;j++)bucket[P[i]^P[j]].push_back({(i<48?1ULL<<(i/2):0)^(j<48?1ULL<<(j/2):0),sg[i]^sg[j]});
 bool ok=true;for(int d=0;d<M;d++)if((int)bucket[d].size()<2*need-(d==0))ok=false;
 if(!ok){invalid++;profile++;continue;}
 for(int d=0;d<M;d++)if((int)bucket[d].size()==2*need-(d==0)){U r=U(need&1)<<25;for(auto [m,v]:bucket[d])r^=m^(U(v)<<25);if(!add(r)){ok=false;break;}}
 if(!ok){incons++;profile++;continue;}
 // fixed repeated four x tags; choose pair representatives where lower y bits zero.
 for(int i=0;i<core;i++)ok&=add((1ULL<<i)|(U((base[i]>>dim)&1)<<25));
 for(int i=core;i<24;i++)if((Y[i]&((1<<dim)-1))==0&&(Y[i]>>dim&1))ok&=add(1ULL<<i);
 // affine shear x->x+Ly with L(y=1)=0. Pick independent y among
 // unfixed point variables; a fixed representative bit imposes no constraint
 // on shear, since it can always be renormalized by pair swap.
 add(1ULL<<24);set<int>span{0};if(F1)span.insert(F1);for(int i=0;i<core;i++)if(!span.count(Y[i])){vector<int>S(span.begin(),span.end());for(int x:S)span.insert(x^Y[i]);}for(int i=core;i<24;i++)if(!span.count(Y[i])){if((Y[i]&((1<<dim)-1))==0&&(Y[i]>>dim&1))continue;vector<int>S(span.begin(),span.end());for(int x:S)span.insert(x^Y[i]);ok&=add(1ULL<<i);}
 if(!ok){incons++;profile++;continue;}
 freev.clear();for(int i=0;i<25;i++)if(!rows[i])freev.push_back(i);
 if(freev.size()>20){capped++;profile++;continue;}
 basebit=complete(0);for(int i=0;i<(int)freev.size();i++)difference[i]=basebit^complete(1ULL<<freev[i]);
 order.clear();for(int d=0;d<M;d++){order.push_back(d);terms[d].clear();cbase[d]=0;map<U,int>tmp;
 for(auto [m,v]:bucket[d]){cbase[d]+=v;if(m)tmp[m]+=v?-1:1;}
 for(auto [m,v]:tmp)if(v)terms[d].push_back({m,v});}
 for(int u=0;u<M;u++){active[u]=negative[u]=0;fixedw[u]=2-2*(sg[49]^__builtin_parity(u&P[49]));for(int i=0;i<24;i++){int a=sg[2*i]^__builtin_parity(u&P[2*i]),z=sg[2*i+1]^__builtin_parity(u&P[2*i+1]);if(a==z){active[u]|=1ULL<<i;if(a)negative[u]|=1ULL<<i;}}}sort(order.begin(),order.end(),[](int a,int b){return bucket[a].size()<bucket[b].size();});
 scorebest=9999;nodes=survivors=0;rec(0,basebit);total+=nodes;lifts+=survivors;out("BEST",bitsbest);profile++;
 }
 cerr<<"profiles "<<profile<<" invalid "<<invalid<<" inconsistent "<<incons<<" cap "<<capped<<" nodes "<<total<<" valid_lifts "<<lifts<<endl;
}
