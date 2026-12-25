// Compact rollback parity DSU for exact incremental insertion.
struct RollbackColor {
 array<int,N>p,sz,px,fix;array<bool,N>in;
 struct Change{int child,root,oldsize,oldfix;};vector<Change>hist;
 RollbackColor(State const&s){
  for(int i=0;i<N;i++){p[i]=i;sz[i]=1;px[i]=0;fix[i]=-1;in[i]=s.in[i];}
  array<int,N>rep;rep.fill(-1);
  for(int x:s.V)if(rep[s.comp[x]]<0){rep[s.comp[x]]=x;if(s.pin[s.comp[x]]>=0)fix[x]=s.pin[s.comp[x]]^s.par[x];}
  for(int x:s.V){int r=rep[s.comp[x]];if(x!=r){p[x]=r;px[x]=s.par[x]^s.par[r];sz[r]++;}}
 }
 pair<int,int>find(int x)const{int a=0;while(p[x]!=x){a^=px[x];x=p[x];}return {x,a};}
 bool force(int x,int c){auto[r,a]=find(x);int v=c^a;if(fix[r]>=0)return fix[r]==v;hist.push_back({-1,r,0,fix[r]});fix[r]=v;return true;}
 bool join(int x,int y,int d){auto[a,u]=find(x);auto[b,v]=find(y);d^=u^v;if(a==b)return d==0;
  if(sz[a]<sz[b])swap(a,b);
  if(fix[a]>=0&&fix[b]>=0&&(fix[a]^fix[b])!=d)return false;
  hist.push_back({b,a,sz[a],fix[a]});p[b]=a;px[b]=d;sz[a]+=sz[b];if(fix[a]<0&&fix[b]>=0)fix[a]=fix[b]^d;return true;
 }
 int checkpoint()const{return hist.size();}
 void rollback(int mark){while((int)hist.size()>mark){auto c=hist.back();hist.pop_back();fix[c.root]=c.oldfix;if(c.child>=0){p[c.child]=c.child;px[c.child]=0;sz[c.root]=c.oldsize;}}}
 bool insert(int x){
  assert(!in[x]&&p[x]==x&&fix[x]<0);in[x]=true;
  for(int y:sw[x])if(in[y]&&!join(x,y,1))return false;
  for(int y:inc[x])if(in[y]&&(!force(x,0)||!force(y,1)))return false;
  for(int y:downward[x])if(in[y]&&(!force(x,1)||!force(y,0)))return false;
  return true;
 }
 void undo(int x,int mark){rollback(mark);in[x]=false;assert(p[x]==x&&fix[x]<0);}
};
