#include<bits/stdc++.h>
using namespace std;int D(int a,int b){unsigned x=a^b;return __builtin_popcount((x|(x>>1))&0x5555);}
int main(int ac,char**av){ifstream f(av[1]);string l;vector<int>W;int n=0;while(f>>l){n=l.size();int w=0;for(int i=0;i<n;i++)w|=(l[i]-'0')<<(2*i);W.push_back(w);}int N=W.size(),d=atoi(av[2]),target=atoi(av[3]),trials=atoi(av[4]),seed=atoi(av[5]);mt19937 r(seed);vector<vector<uint8_t>>A(N,vector<uint8_t>(N));vector<vector<int>>nb(N);for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(D(W[i],W[j])<d){A[i][j]=A[j][i]=1;nb[i].push_back(j);nb[j].push_back(i);}
auto t=chrono::steady_clock::now();int best=0,ub=N;vector<int>bestC;for(int q=0;q<trials;q++){
 // partition conflict graph into cliques, giving unconditional pool upper bound
 vector<int>U(N);iota(U.begin(),U.end(),0);vector<bool>used(N);shuffle(U.begin(),U.end(),r);int cl=0;
 for(int x:U)if(!used[x]){cl++;vector<int>C={x};used[x]=true;vector<int>L=nb[x];shuffle(L.begin(),L.end(),r);for(int y:L)if(!used[y]&&all_of(C.begin(),C.end(),[&](int z){return A[y][z];})){C.push_back(y);used[y]=true;}}
 ub=min(ub,cl);if(ub<target){cout<<"pool upper "<<ub<<" by clique partition after "<<q+1<<" trials"<<endl;break;}
 // minimum-residual-degree independent-set construction
 vector<bool>avail(N,true),in(N);vector<int>deg(N),cnt(N);for(int i=0;i<N;i++)deg[i]=nb[i].size();vector<int>C;
 auto add=[&](int x){in[x]=true;C.push_back(x);for(int y:nb[x])cnt[y]++;};auto rem=[&](int x){in[x]=false;auto p=find(C.begin(),C.end(),x);*p=C.back();C.pop_back();for(int y:nb[x])cnt[y]--;};
 for(;;){int x=-1;for(int i=0;i<N;i++)if(avail[i]&&(x<0||deg[i]<deg[x]||deg[i]==deg[x]&&r()%5==0))x=i;if(x<0)break;add(x);avail[x]=false;for(int y:nb[x])if(avail[y]){avail[y]=false;for(int z:nb[y])if(avail[z])deg[z]--;}}
 for(;;){bool change=false;for(int x=0;x<N;x++)if(!in[x]&&!cnt[x]){add(x);change=true;}if(change)continue;vector<vector<int>>B(N);for(int x=0;x<N;x++)if(!in[x]&&cnt[x]==1)for(int y:nb[x])if(in[y]){B[y].push_back(x);break;}
 for(int y:C){auto&v=B[y];for(int i=0;!change&&i<(int)v.size();i++)for(int j=i+1;j<(int)v.size();j++)if(!A[v[i]][v[j]]){rem(y);add(v[i]);add(v[j]);change=true;break;}if(change)break;}if(!change)break;}
 if((int)C.size()>best){best=C.size();bestC=C;cout<<"best "<<best<<" ub "<<ub<<" trial "<<q<<endl;if(best>=target){ofstream o("answer-"+to_string(n)+"-"+to_string(d)+"-puncture-pool.txt");for(int a:C){for(int b:C)if(a!=b)assert(D(W[a],W[b])>=d);for(int i=0;i<n;i++)o<<(W[a]>>(2*i)&3);o<<"\n";}return 0;}}
 }
 cout<<"DONE best "<<best<<" clique upper "<<ub<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
