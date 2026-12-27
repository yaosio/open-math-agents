"""Exact parity tuple controls extending F48 split to nonzero B centroid."""
from itertools import product
for s in (0,1):
 V=[]
 for a,b,u,v in product(range(-12,13,2),range(-6,7,2),range(-20,21,2),range(-12,13,2)):
  if (a+b)%4!=2-2*s or (a-b)%4!=2-2*s or (u+v)%4 or (u-v)%4:continue
  if max(abs(a+b)+abs(u+v-1),abs(a-b)+abs(u-v-1))>13:continue
  if abs(a*v+b*(u-1))>2:continue
  V.append((a,b,u,v))
 assert len(V)==(86 if s==0 else 119)
 assert all((a*v+b*(u-1)-b)%4==0 for a,b,u,v in V)
 if not s:
  assert all(u%4==0 and v==0 for a,b,u,v in V if b==0)
  assert all(u%4==2 for a,b,u,v in V if abs(b)==4)
  assert all(abs(a)==abs(u)==abs(v)==4 for a,b,u,v in V if abs(b)==6 and u%4==0)
 else:
  assert all(abs(b)!=4 for a,b,u,v in V)
  assert all((u,v) in ((0,-4),(0,4),(-2,-2),(-2,2),(2,-2),(2,2))
             for a,b,u,v in V if abs(b)==6)
 print('s-evaluation',s,'types',len(V))
