import numpy as np,collections
# Min sum of 31 parent costs. Each nonprincipal character on W-annihilator
# lies in exactly 15 of the 31 rank-five-parent annihilators.
def load(E):
 P={}
 for f in ['a49-X5-parent-L23.log','a49-X5-parent-e22.log']+(['a49-X5-parent-E98-e20-21.log']if E==98 else []):
  for l in open(f):
   if l.startswith('Q '):
    p=l.split();b,t,e,g=map(int,p[1:5]);co=int(p[6])
    if co>E-98:continue
    key=(b,t,e,int(bool(g)));P[key]=min(P.get(key,999),co)
 return P
def solve(P,b,t,e,inside):
 goal=(18-b,31-t,46-e,16+e-b*t)
 if min(goal)<0:return 999
 D=[{},{}]
 for (B,T,E,g),c in P.items():
  if B>=b and T>=t and E>=e:
   x,y,z=B-b,T-t,E-e;a=(x,y,z,x*y)
   if all(v<=w for v,w in zip(a,goal)):D[g][a]=min(D[g].get(a,999),c)
 if not D[0]or(not inside and not D[1]):return 999
 shape=tuple(v+1 for v in goal);a=np.full(shape,999,dtype=np.int16)
 if inside:a[(0,0,0,0)]=0
 else:
  for x,c in D[0].items():a[x]=c
 for k in range(31 if inside else 30):
  q=np.full_like(a,999)
  for d,c in D[0 if inside else 1].items():
   src=tuple(slice(0,n-v)for n,v in zip(shape,d));dst=tuple(slice(v,n)for n,v in zip(shape,d))
   np.minimum(q[dst],a[src]+c,out=q[dst])
  a=q
  if not (a<999).any():return 999
 return int(a[goal])
for E in range(98,131,4):
 P=load(E);print('E',E,flush=True)
 for e in range(25,19 if E==98 else 21,-1):
  for b in range(5,10):
   for t in range(5,10):
    for inside in range(2):
     c=solve(P,b,t,e,inside)
     if c<999:print(e,b,t,inside,'costsum',c,'lower',(c+14)//15,'allowed',(c+14)//15<=E-98,flush=True)
