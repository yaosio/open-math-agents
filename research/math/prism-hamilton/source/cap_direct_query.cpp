#define main old_main
#include "port_signatures.cpp"
#undef main
int main(){int n,m,w,a,b;cin>>n>>m>>w>>a>>b;vector<pair<int,int>>F;vector<int>P;auto mapv=[&](int v){return v-(v>w);};for(int i=0;i<m;i++){int u,v;cin>>u>>v;if(u==w)P.push_back(mapv(v));else if(v==w)P.push_back(mapv(u));else F.push_back({mapv(u),mapv(v)});}int ia=find(P.begin(),P.end(),mapv(a))-P.begin(), ib=find(P.begin(),P.end(),mapv(b))-P.begin();Solver S(F,P,n-1);auto r=S.query(ia,ib+3,3);cout<<"mask "<<r<<" nodes "<<S.nodes<<" ports "<<ia<<","<<ib<<"\n";}
