// Exact mixing of lower/upper last-bit slices of an asymmetric code.
// Cross conflicts iff upper residual b subset lower residual a
// with |a\b|<=1. Max independent in bipartite graph by max matching.
#include<bits/stdc++.h>
using namespace std;
bool bad(int a,int b){return max(__builtin_popcount((unsigned)(a&~b)),__builtin_popcount((unsigned)(b&~a)))<=1;}
vector<int>read(string p){ifstream f(p);string s;vector<int>C;while(f>>s)C.push_back(stoi(s,nullptr,2));for(int i=0;i<(int)C.size();i++)for(int j=0;j<i;j++)assert(!bad(C[i],C[j]));return C;}
int main(int ac,char**av){int trials=atoi(av[1]),seed=atoi(av[2]);mt19937 r(seed);vector<vector<int>>P;for(int i=3;i<ac;i++)P.push_back(read(av[i]));int N=P.size();int best=0;auto t=chrono::steady_clock::now();
 auto test=[&](vector<int>const&A,vector<int>const&B,int a,int b){
 int owner[1024];fill(owner,owner+1024,-1);for(int i=0;i<(int)B.size();i++)owner[B[i]]=i;
 vector<vector<int>>E(A.size());for(int i=0;i<(int)A.size();i++){int w=A[i];if(owner[w]>=0)E[i].push_back(owner[w]);for(int q=w;q;q&=q-1){int z=w^(q&-q);if(owner[z]>=0)E[i].push_back(owner[z]);}}
 vector<int>ma(A.size(),-1),mb(B.size(),-1),order(A.size()),seen(B.size());iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[&](int i,int j){return E[i].size()<E[j].size();});int matched=0,stamp=0;
 for(int i:order)for(int j:E[i])if(mb[j]<0){ma[i]=j;mb[j]=i;matched++;break;}
 // Early rejection: matching lower bound already enough to rule out gain.
 if((int)A.size()+(int)B.size()-matched<=best)return false;
 auto dfs=[&](auto&&self,int i)->bool{for(int j:E[i])if(seen[j]!=stamp){seen[j]=stamp;if(mb[j]<0||self(self,mb[j])){mb[j]=i;ma[i]=j;return true;}}return false;};
 for(int i:order)if(ma[i]<0){stamp++;if(dfs(dfs,i)){matched++;if((int)A.size()+(int)B.size()-matched<=best)return false;}}
 int val=A.size()+B.size()-matched;if(val<=best)return false;
 vector<int>Q;vector<bool>L(A.size()),R(B.size());for(int i=0;i<(int)A.size();i++)if(ma[i]<0){L[i]=true;Q.push_back(i);}for(size_t i=0;i<Q.size();i++)for(int j:E[Q[i]])if(j!=ma[Q[i]]&&!R[j]){R[j]=true;if(mb[j]>=0&&!L[mb[j]]){L[mb[j]]=true;Q.push_back(mb[j]);}}
 vector<int>C;for(int i=0;i<(int)A.size();i++)if(L[i])C.push_back(A[i]);for(int j=0;j<(int)B.size();j++)if(!R[j])C.push_back(B[j]|1024);
 assert((int)C.size()==val);for(int i=0;i<val;i++)for(int j=0;j<i;j++)assert(!bad(C[i],C[j]));best=val;
 cout<<"best "<<best<<" parents "<<a<<","<<b<<" sizes "<<A.size()<<","<<B.size()<<" matching "<<matched<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 ofstream f(best>=199?"answer-split-matching.txt":"best-split-matching.txt");for(int x:C){for(int j=10;j>=0;j--)f<<(x>>j&1);f<<"\n";}return best>=199;};
 for(int a=0;a<N;a++)for(int b=0;b<N;b++){if(test(P[a],P[b],a,b))return 0;vector<int>B=P[b];for(int&x:B)x^=1023;if(test(P[a],B,a,b))return 0;}
 for(int q=0;q<trials;q++){int a=r()%N,b=r()%N;vector<int>p(10);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),r);bool inv=r()%2;vector<int>B;for(int w:P[b]){int x=0;for(int i=0;i<10;i++)if(w>>i&1)x|=1<<p[i];B.push_back(x^(inv?1023:0));}if(test(P[a],B,a,b))return 0;}
 cout<<"DONE best "<<best<<" randomized trials "<<trials<<" parents "<<N<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
