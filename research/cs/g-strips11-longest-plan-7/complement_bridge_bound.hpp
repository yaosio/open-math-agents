// Conditional weak-component complement incidence multigraph.
// Every bridge variable changes at most twice in a shortest plan;
// if endpoints disagree exactly once. For each bridge-free edge block,
// reorder each adjacent subtree excursion so at most one inward-event
// requires a block waypoint per incident bridge; freeze that block's
// external guards between events. Then use smaller-variable diameter.
// For an incidence ring block, only one conditional neighbor per row
// remains after freezing incident bridges; ring maxima 1,3,5,7,9,11
// exact from complement_ring_max.cpp (r7 functional theorem <=50).
int complement_bridge_upper(S const&s,int goal,int n){
 int P=2*n,ds[14];iota(ds,ds+P,0);auto root=[&](int x){while(ds[x]!=x)x=ds[x]=ds[ds[x]];return x;};
 for(int e=0;e<P;e++){unsigned q=s.a[e]&~(1u<<(e^1));while(q){int p=__builtin_ctz(q);q&=q-1;ds[root(p)]=root(e);}}
 int x[7],y[7];for(int i=0;i<n;i++){x[i]=root(2*i);y[i]=root(2*i+1);}
 auto flood=[&](int start,int banned,unsigned mask){unsigned R=1u<<start,prev=0;while(R!=prev){prev=R;for(int i=0;i<n;i++)if(i!=banned&&(mask>>i&1)&&((R>>x[i]&1)||(R>>y[i]&1)))R|=(1u<<x[i])|(1u<<y[i]);}return R;};
 unsigned all=(1u<<n)-1,bridges=0;int cost=0;
 for(int i=0;i<n;i++)if(x[i]!=y[i]&&!(flood(x[i],i,all)>>y[i]&1)){bridges|=1u<<i;cost+=2-(goal>>i&1);}
 unsigned left=0;for(int i=0;i<n;i++)left|=(1u<<x[i])|(1u<<y[i]);
 constexpr int M[8]={0,1,3,7,15,29,39,127},RING[8]={0,1,3,5,7,9,11,50};
 while(left){int a=__builtin_ctz(left);unsigned V=flood(a,-1,all&~bridges);left&=~V;int degree[14]{},r=0,k=0;
  for(int i=0;i<n;i++){bool u=V>>x[i]&1,v=V>>y[i]&1;
   if(bridges>>i&1){k+=u+v;continue;}
   if(u&&v){r++;degree[x[i]]++;degree[y[i]]++;}
  }
  bool ring=r>0;for(unsigned q=V;q;q&=q-1){int p=__builtin_ctz(q);ring&=degree[p]==2;}
  cost+=(k+1)*(ring?RING[r]:M[r]);
 }
 return cost;
}
