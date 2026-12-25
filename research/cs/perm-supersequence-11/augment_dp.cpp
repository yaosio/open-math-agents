// Exact DP for ALL insertion patterns repairing a fixed set of missing
// permutations. State = original-word gap, greedy progress in each missing
// permutation, remaining insertion count. A skip or insert advances all
// greedy automata simultaneously. Counts include distinct insertion paths
// yielding the same string; exact zero/nonzero and valid pruning.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using S=uint32_t;
vector<int>W;vector<array<int,11>>P;int L,NM;S goal;unordered_map<U,U>memo;long long calls=0;
S advance(S s,int x){for(int i=0;i<NM;i++){int k=(s>>(4*i))&15;if(k<11&&P[i][k]==x)s+=1u<<(4*i);}return s;}
bool finish(int p,S s){for(;p<L&&s!=goal;p++)s=advance(s,W[p]);return s==goal;}
U choose(int n,int k){U z=1;for(int i=1;i<=k;i++)z=z*(n-i+1)/i;return z;}
U p11(int r){U z=1;while(r--)z*=11;return z;}
U count(int p,S s,int r){
 if(s==goal)return choose(L-p+r,r)*p11(r); // distribute ordered tokens among remaining gaps
 if(!r)return finish(p,s);
 U key=(U(s)<<12)|(U(p)<<5)|r;auto it=memo.find(key);if(it!=memo.end())return it->second;calls++;
 U z=0;if(p<L)z=count(p+1,advance(s,W[p]),r);
 // Expected letters can share an effect; count nonadvancing choices
 // in one branch rather than eleven copies of the same state.
 int non=0;for(int x=0;x<11;x++){S q=advance(s,x);if(q==s)non++;else z+=count(p,q,r-1);}
 if(non)z+=U(non)*count(p,s,r-1);
 memo[key]=z;return z;
}
int main(int ac,char**av){ifstream f(av[1]);for(int x;f>>x;)W.push_back(x-1);L=W.size();ifstream h(av[2]);for(string s;h>>s;){array<int,11>q;for(int i=0;i<11;i++)q[i]=s[i]-'A';P.push_back(q);}NM=P.size();assert(NM<=8);for(int i=0;i<NM;i++)goal|=11u<<(4*i);
 int R=atoi(av[3]);auto t=chrono::steady_clock::now();for(int r=0;r<=R;r++){U c=count(0,0,r);cout<<"insertions "<<r<<" successful paths "<<c<<" raw "<<choose(L+r,r)*p11(r)<<" states "<<memo.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
}
