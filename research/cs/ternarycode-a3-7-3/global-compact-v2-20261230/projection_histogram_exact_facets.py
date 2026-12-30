"""Discover convex hull facets of exact per-projection integer moments.
Floating Qhull is discovery only; every retained integer inequality
is independently checked on all exact enumerated moment tuples.
"""
import numpy as np,itertools as I,math,json,sys,time
from scipy.spatial import ConvexHull,QhullError
X=np.loadtxt(sys.argv[1],dtype=np.int64);assert X.shape==(222880,6)
names=['R','J3','J4','F2','R2','n6plus']
def det(A):
 if len(A)==1:return int(A[0][0])
 return sum((-1)**i*int(A[0][i])*det([r[:i]+r[i+1:] for r in A[1:]]) for i in range(len(A)))
def norm(P):
 d=len(P[0]);A=[[int(a)-int(b) for a,b in zip(p,P[0])] for p in P[1:]]
 v=[(-1)**i*det([r[:i]+r[i+1:] for r in A]) for i in range(d)]
 g=math.gcd(*map(abs,v));return tuple(x//g for x in v) if g else None
results={}
sets=[(0,1,2),(0,3,4),(0,1,4),(0,2,4),(0,5),(0,1,5),(0,2,5),(0,1,2,5),(0,1,2,4),(0,1,3,4),(0,2,3,4)]
for J in sets:
 t=time.monotonic();A=np.unique(X[:,J],axis=0);
 try:h=ConvexHull(A.astype(np.float64))
 except QhullError:print("skip affine-dependent",J,flush=True);continue
 found=set()
 for simplex in h.simplices:
  z=norm(A[simplex].tolist())
  if z is None:continue
  b=sum(int(a)*v for a,v in zip(A[simplex[0]],z))
  if sum(int(np.max(np.abs(A[:,i])))*abs(v) for i,v in enumerate(z))>=2**62:
   vals=[sum(int(a)*v for a,v in zip(row,z)) for row in A];lo,hi=min(vals),max(vals)
  else:
   vals=A@np.array(z,dtype=np.int64);lo,hi=int(vals.min()),int(vals.max())
  if hi<=b:pass
  elif lo>=b:z=tuple(-v for v in z);b=-b
  else:continue # reject numerical facet
  full=tuple(z[J.index(i)] if i in J else 0 for i in range(6))
  found.add((full,b));results[full]=min(results.get(full,b),b)
 print('dimensions',tuple(names[j] for j in J),'points',len(A),'vertices',len(h.vertices),'exact facets',len(found),'secs',round(time.monotonic()-t,3),flush=True)
json.dump([dict(coeff=list(z),rhs=b) for z,b in sorted(results.items())],open(sys.argv[2],'w'),indent=1)
print('total unique exact verified inequalities',len(results),flush=True)
