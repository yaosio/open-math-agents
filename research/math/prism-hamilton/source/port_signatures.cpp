// Exact three-port prism path-cover signatures; stop once 2 distinct pairings found per queried exit.
#include <bits/stdc++.h>
using namespace std;using U=__uint128_t;
int pop(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int low(U x){uint64_t lo=x;return lo?__builtin_ctzll(lo):64+__builtin_ctzll((uint64_t)(x>>64));}
struct Solver{
 int n,k,m; vector<pair<int,int>> E;vector<U>I;uint64_t nodes=0;int found=0,goal=2; int si,sj;
 Solver(vector<pair<int,int>> G,vector<int> ports,int N):n(N),k(2*N){for(int z=0;z<2;z++)for(auto [a,b]:G)E.push_back({a+n*z,b+n*z});for(int i=0;i<n;i++)E.push_back({i,i+n});for(int z=0;z<2;z++)for(int j=0;j<3;j++)E.push_back({ports[j]+n*z,k+3*z+j});m=E.size();if(m>=128)abort();I.resize(k);for(int i=0;i<m;i++){auto[a,b]=E[i];I[a]|=U(1)<<i;if(b<k)I[b]|=U(1)<<i;}for(U a:I)if(pop(a)!=4)abort();}
 // connected monochrome components must each end on exactly two boundary ports.
 int pairing(U red,bool color){int g[70][2]={}, deg[70]={},seen[70]={};for(int i=0;i<m;i++)if(bool(red>>i&1)==color){auto[a,b]=E[i];g[a][deg[a]++]=b;g[b][deg[b]++]=a;}int rs=0;int partner[6];fill(partner,partner+6,-1);for(int v=0;v<k+6;v++)if(deg[v]&&!seen[v]){int q[70];int count=1;int ends[6],ec=0;q[0]=v;seen[v]=1;for(int j=0;j<count;j++){int a=q[j];if(a>=k)ends[ec++]=a-k;for(int t=0;t<deg[a];t++){int b=g[a][t];if(!seen[b])seen[b]=1,q[count++]=b;}}if(ec!=2)return -1;partner[ends[0]]=ends[1];partner[ends[1]]=ends[0];rs++;}if(color)return rs==1?0:-1;if(rs!=2)return -1;int a=0;while(partner[a]<0)a++;int b=partner[a];int pos=0;for(int i=a+1;i<b;i++)if(partner[i]>=0)pos++;return pos;}
 void dfs(U assigned,U red){nodes++; U best=0;int need=0,bscore=100;bool changed;
 do{changed=false;best=0;bscore=100;for(U row:I){U f=row&~assigned;int p=2-pop(row&red),q=pop(f);if(p<0||p>q)return;if(!q)continue;if(!p||p==q){assigned|=f;if(p)red|=f;changed=true;continue;}int score=q==4?6:q==3?3:2;if(score<bscore){best=f;need=p;bscore=score;}}}while(changed);
 if(!best){int p=pairing(red,true);if(p==-1)return;int q=pairing(red,false);if(q>=0)found|=1<<q;return;}
 for(U s=best;;s=(s-1)&best){if(pop(s)==need){dfs(assigned|best,red|s);if(__builtin_popcount(found)>=goal)return;}if(!s)break;}
 }
 int query(int i,int j,int g=2){goal=g;found=0;si=i;sj=j;U stub=U(63)<<(m-6);U red=(U(1)<< (m-6+i))|(U(1)<<(m-6+j));dfs(stub,red);return found;}
};
int main(int argc,char**argv){int maxgraphs=argc>1?atoi(argv[1]):1000000;string line;int count=0,caps=0,fail=0;uint64_t nodes=0;while(getline(cin,line)&&count<maxgraphs){istringstream in(line);int N;string s;if(!(in>>N>>s))continue;vector<pair<int,int>> E;int u=0;for(char c:s){if(c==','){u++;continue;}int v=c-'a';if(u<v)E.push_back({u,v});}count++;for(int w=0;w<N;w++){vector<pair<int,int>> F;vector<int>P;auto mapv=[&](int v){return v-(v>w);};for(auto[a,b]:E){if(a==w)P.push_back(mapv(b));else if(b==w)P.push_back(mapv(a));else F.push_back({mapv(a),mapv(b)});}Solver S(F,P,N-1);caps++;bool bad=false;for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){int r=S.query(i,j+3);if(__builtin_popcount(r)<2){cout<<"FAIL "<<line<<" cap "<<w<<" ports "<<i<<","<<j<<" mask "<<r<<"\n";bad=true;}}fail+=bad;nodes+=S.nodes;}if(count%20==0)cerr<<"progress "<<count<<" caps "<<caps<<" failed "<<fail<<" nodes "<<nodes<<"\n";}
 cout<<"graphs "<<count<<" caps "<<caps<<" failed "<<fail<<" nodes "<<nodes<<"\n";
}
