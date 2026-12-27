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

allp=P[:]
for b,t,e,inside in [(5,6,25,0),(6,6,25,0)]:
 print('ROOT',b,t,e,inside)
 for typ in allp:
  B,T,E,G=typ
  if B<b or T<t or E<e:continue
  P=[p for p in allp if p!=typ]
  if not solve(b,t,e,inside):print('forced',typ)
 P=allp
 for es in [26,27,29]:
  P=[p for p in allp if p[2]<es]
  print('must e>=',es,not solve(b,t,e,inside))
 P=allp
