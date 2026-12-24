// Rank-aware additional charge using a bipartite matching.
// For each charged-low candidate x and charged-high candidate y, an edge
// proves at least one of the pair needs a fresh comparison. Weak equality
// edges are omitted for the actual selected retained key.
int rankCharge(const P&p,U lo,U hi,int base,U *potX=nullptr,U *potY=nullptr){
 if(!lo||!hi)return base;
 U S=p.full()&~(lo|hi); U xpot=0,ypot=0;
 array<U,16>A{},B{};int nx=0,ny=0;
 for(U z=lo;z;z&=z-1){int x=low(z);U a=p.a[x]&~hi;if(!(a&lo)){xpot|=bit(x);if(a)A[nx++]=a;}}
 for(U z=hi;z;z&=z-1){int y=low(z);U b=p.b[y]&~lo;if(!(b&hi)){ypot|=bit(y);if(b)B[ny++]=b;}}
 if(!nx||!ny)return base;
 array<U,16>strict{},weak{};array<array<U,16>,16>byPivot{};bool any=false,anyWeak=false;
 for(int i=0;i<nx;i++)for(int j=0;j<ny;j++){
  bool all=true;for(U z=B[j];z;z&=z-1)if(A[i]&~p.a[low(z)]){all=false;break;}
  if(all){strict[i]|=bit(j);any=true;}
  else if(A[i]==B[j]&&pc(A[i])==1){int r=low(A[i]);weak[i]|=bit(j);byPivot[r][i]|=bit(j);any=true;anyWeak=true;}
 }
 if(!any)return base;
 auto match=[&](int e){
  array<int,16>M;M.fill(-1);array<U,16>adj{};
  for(int i=0;i<nx;i++)adj[i]=strict[i]|(weak[i]&~(e<0?0:byPivot[e][i]));
  auto aug=[&](auto&&self,int i,U&seen)->bool{
   for(U z=adj[i]&~seen;z;z&=z-1){int j=low(z);if(seen&bit(j))continue;seen|=bit(j);if(M[j]<0||self(self,M[j],seen)){M[j]=i;return true;}}return false;};
  int c=0;for(int i=0;i<nx;i++){U seen=0;c+=aug(aug,i,seen);}return c;};
 int extra=ny;
 if(!anyWeak)extra=match(-1);
 else {int k=p.k-pc(lo),n=pc(S);for(U z=S;z;z&=z-1){int e=low(z);if(pc(p.b[e]&S)>=k||pc(p.a[e]&S)>n-k)continue;extra=min(extra,match(e));if(!extra)break;}}
 if(extra){if(potX)*potX=xpot;if(potY)*potY=ypot;}
 return base+extra;
}
