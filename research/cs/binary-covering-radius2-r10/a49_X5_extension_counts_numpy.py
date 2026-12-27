import numpy as np
P=[tuple(map(int,l.split()))for l in open('a49-X5-parent-L23-type-table.in')]
def solve(b,t,e,inside):
 goal=(18-b,31-t,46-e,16+e-b*t)
 if min(goal)<0:return False
 D=[set(),set()]
 for B,T,E,g in P:
  if B>=b and T>=t and E>=e:
   x,y,z=B-b,T-t,E-e;a=(x,y,z,x*y)
   if all(v<=w for v,w in zip(a,goal)):D[g].add(a)
 if not D[0]or(not inside and not D[1]):return False
 shape=tuple(v+1 for v in goal);a=np.zeros(shape,dtype=bool)
 if inside:a[(0,0,0,0)]=True
 else:
  for x in D[0]:a[x]=True
 for k in range(31 if inside else 30):
  q=np.zeros_like(a)
  for d in D[0 if inside else 1]:
   src=tuple(slice(0,n-v)for n,v in zip(shape,d));dst=tuple(slice(v,n)for n,v in zip(shape,d))
   q[dst]|=a[src]
  a=q
  if not a.any():return False
 return bool(a[goal])
found=[]
for e in range(26,22,-1):
 for b in range(5,10):
  for t in range(5,10):
   for inside in range(2):
    if solve(b,t,e,inside):found.append((e,b,t,inside));print('KEEP',e,b,t,inside,flush=True)
print('total',len(found))
