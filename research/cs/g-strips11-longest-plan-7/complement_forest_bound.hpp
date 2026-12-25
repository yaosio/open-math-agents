// Every conditional edge is internal to a weak literal component.
// One edge per variable joins its two literal components; loops/parallel
// edges count as cycles. If this incidence multigraph is a forest,
// any shortest plan has length <= sum of squared component edge counts.
// Independent of SCC topology and unconditional rows.
bool complement_forest(S const&s){
 int P=2*n,ds[14];iota(ds,ds+P,0);auto root=[&](int x){while(ds[x]!=x)x=ds[x]=ds[ds[x]];return x;};
 for(int e=0;e<P;e++){unsigned p=s.a[e]&~(1u<<(e^1));while(p){int q=__builtin_ctz(p);p&=p-1;ds[root(q)]=root(e);}}
 int comp[14],z[14];for(int i=0;i<P;i++)comp[i]=root(i),z[i]=i;
 auto r2=[&](int x){while(z[x]!=x)x=z[x]=z[z[x]];return x;};
 for(int i=0;i<n;i++){int a=r2(comp[2*i]),b=r2(comp[2*i+1]);if(a==b)return false;z[a]=b;}
 return true;
}
