"""Test whether the two fresh vertices after a mark remain near one another.
These are heuristic tests of possible invariant, not an inference."""
N=500
p=[0]*(N+1);c=p.copy();r=0;marks=[]
def M(x,u):
 if not x:return u
 a,b=p[x],c[x];p[x]=u;c[x]=M(a,0);return M(b,x)
def distance(a,b,parent):
 d={};k=0
 while a:d[a]=k;a=parent[a];k+=1
 k=0
 while b not in d:b=parent[b];k+=1
 return k+d[b]
worst=0;fail=None
for n in range(1,N+1):
 r=M(r,n)
 if c[r]==0:marks.append(n)
 par=[0]*(N+1)
 for x in range(1,n+1):
  if p[x]:par[p[x]]=x
  if c[x]:par[c[x]]=x
 for i in marks:
  if i+2>n:continue
  dis=distance(i+1,i+2,par)
  if dis>worst:worst=dis
  if dis>2 and fail is None:fail=(i,n,dis)
print('first distance>2',fail,'max pair distance',worst)
