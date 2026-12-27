"""Maximum vertex-disjoint connected triples in the snoc binary tree.
Heuristic candidate for global mark charging. DP exact on each tree."""
import sys
def run(N):
 p=[0]*(N+1);c=p.copy();r=0;m=0;bad=0;bad2=0;last=0;prev2=0;flags=[0];first=None
 def M(x,u):
  if not x:return u
  a,b=p[x],c[x];p[x]=u;c[x]=M(a,0);return M(b,x)
 def dp(x):
  if not x:return (0,-100000,-100000,-100000)
  a=dp(p[x]);b=dp(c[x])
  aa=max(a[0],a[3]+1);bb=max(b[0],b[3]+1)
  f=[aa+bb,aa+bb,-100000,-100000]
  f[2]=max(a[1]+bb,b[1]+aa)
  f[3]=max(a[2]+bb,b[2]+aa,a[1]+b[1])
  return tuple(f)
 vals=[0];mingap=9999
 for n in range(1,N+1):
  r=M(r,n);hit=not c[r];m+=hit;flags.append(hit)
  d=dp(r);v=max(d[0],d[3]+1);vals.append(v)
  if n>=18:
   mingap=min(mingap,v-m)
   if v<m:
    bad+=1
    if first is None:first=(n,v,m)
  if n>=3 and v<vals[n-2]+flags[n-2]:bad2+=1
 print('N',N,'first packing<marks',first,'count',bad,'min capacity minus marks',mingap,'two-step monotonic fails',bad2)
if __name__=='__main__':run(int(sys.argv[1]))
