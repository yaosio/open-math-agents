#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int id(int a,int i,int j){return (a*5+i)*5+(j%5+5)%5;}
U cover[49],all=(1ULL<<49)-1;long long hist[50]{},nodes=0;int maxdef;ofstream out;
void dfs(int p,int k,U S,U R){nodes++;int uncovered=49-__builtin_popcountll(R);
 if(uncovered>maxdef+8*k)return;
 if(!k){hist[uncovered]++;if(uncovered<=maxdef)out<<S<<" "<<uncovered<<"\n";return;}
 for(int i=p;i<=49-k;i++)dfs(i+1,k-1,S|1ULL<<i,R|cover[i]);
}
int main(int ac,char**av){maxdef=atoi(av[1]);for(int a=0;a<2;a++)for(int i=0;i<5;i++)for(int j=0;j<5;j++){int u=id(a,i,j);if(!u)continue;vector<int>N{u,id(a,i,j+1+a),id(a,i,j-1-a)};for(int l=0;l<5;l++)N.push_back(id(1-a,l,j+(a?-1:1)*i*l));for(int v:N)if(v)cover[u-1]|=1ULL<<(v-1);}
 out.open("hs-classes-"+to_string(maxdef)+".txt");auto t=chrono::steady_clock::now();dfs(0,7,0,0);
 cout<<"maxdef "<<maxdef<<" nodes "<<nodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;for(int i=0;i<=maxdef;i++)cout<<i<<" "<<hist[i]<<endl;
}
