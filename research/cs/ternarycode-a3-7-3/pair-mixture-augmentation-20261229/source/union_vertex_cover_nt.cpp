// Exact vertex cover on union of several verified independent codes.
// Degree-0/1 and high-degree reductions, greedy matching + bipartite
// double-cover LP lower bound, branch cover vertex vs cover all neighbors.
// Positive independent set independently checked by caller.
#include<bits/stdc++.h>
using namespace std;constexpr int M=512;using B=bitset<M>;int N,ids[M],deadlineMs;B adj[M],answer;long long nodes;bool capped;chrono::steady_clock::time_point start;unsigned F[2187];
int hd(int a,int b){unsigned z=F[a]^F[b];return __builtin_popcount((z|(z>>1))&0x5555);}
int first(const B&x){return x._Find_first();}
bool augment(int u,const B&active,int *mate,bool*seen){for(int v=first(adj[u]&active);v<M;v=(adj[u]&active)._Find_next(v)){if(seen[v])continue;seen[v]=true;if(mate[v]<0||augment(mate[v],active,mate,seen)){mate[v]=u;return true;}}return false;}
// Nemhauser-Trotter: half-integral vertex-cover optimum from double graph.
// There exists an integral optimum taking all x=1 and no x=0 vertices.
int nt(B P,int k,B &ones,B &zeros){
 int mate[M],inv[M];fill(mate,mate+N,-1);fill(inv,inv+N,-1);int n=0;
 for(int u=first(P);u<M;u=P._Find_next(u)){bool seen[M]={};if(augment(u,P,mate,seen)&&++n>2*k)return (n+1)/2;}
 for(int v=first(P);v<M;v=P._Find_next(v))if(mate[v]>=0)inv[mate[v]]=v;
 B L,R;queue<int>q;for(int u=first(P);u<M;u=P._Find_next(u))if(inv[u]<0){L.set(u);q.push(u);}
 while(!q.empty()){int u=q.front();q.pop();B edges=adj[u]&P&~R;if(inv[u]>=0)edges.reset(inv[u]);for(int v=first(edges);v<M;v=edges._Find_next(v)){R.set(v);int w=mate[v];if(w>=0&&!L[w]){L.set(w);q.push(w);}}}
 B CL=P&~L,CR=R;assert((int)(CL.count()+CR.count())==n);
 ones=CL&CR;zeros=P&~(CL|CR);
 return (n+1)/2;
}
bool dfs(B P,int k,B cover){if(++nodes%256==0&&chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now()-start).count()>deadlineMs){capped=true;return false;}
 if(k<0)return false;
 while(true){bool changed=false;int v;for(v=first(P);v<M;v=P._Find_next(v)){B q=adj[v]&P;int d=q.count();if(!d){P.reset(v);changed=true;break;}if(d==1){int u=first(q);cover.set(u);P.reset(u);P.reset(v);k--;changed=true;break;}if(d>k){cover.set(v);P.reset(v);k--;changed=true;break;}}if(k<0)return false;if(!changed)break;}
 if(P.none()){answer=cover;return true;}
 B R=P;int match=0;while(R.any()){int v=first(R);R.reset(v);int u=first(adj[v]&R);if(u<M){R.reset(u);if(++match>k)return false;}}
 B ones,zeros;if(nt(P,k,ones,zeros)>k)return false;if((ones|zeros).any())return dfs(P&~(ones|zeros),k-(int)ones.count(),cover|ones);
 int best=-1,deg=-1;for(int v=first(P);v<M;v=P._Find_next(v)){int d=(adj[v]&P).count();if(d>deg)deg=d,best=v;}assert(best>=0&&deg>=2);
 B Q=P;Q.reset(best);B c=cover;c.set(best);if(dfs(Q,k-1,c))return true;if(capped)return false;
 B neighbors=adj[best]&Q;c=cover|neighbors;Q&=~neighbors;if(dfs(Q,k-deg,c))return true;return false;
}
int main(int argc,char**argv){deadlineMs=stoi(argv[1]);for(int i=0;i<2187;i++){int x=i;for(int j=0;j<7;j++){F[i]|=(x%3)<<(2*j);x/=3;}}
 while(cin>>N){assert(N<=M&&N>=100);for(int i=0;i<N;i++)cin>>ids[i];B P;for(int i=0;i<N;i++){P.set(i);adj[i].reset();for(int j=0;j<N;j++)if(i!=j&&hd(ids[i],ids[j])<3)adj[i].set(j);}
 nodes=0;capped=false;start=chrono::steady_clock::now();bool ok=dfs(P,N-100,{});cout<<(ok?10:capped?0:20)<<" "<<nodes<<" "<<chrono::duration<double>(chrono::steady_clock::now()-start).count();if(ok){int k=N-answer.count();assert(k>=100);for(int i=0;i<N;i++)if(!answer[i])cout<<" "<<ids[i];}cout<<endl;
 }
}
