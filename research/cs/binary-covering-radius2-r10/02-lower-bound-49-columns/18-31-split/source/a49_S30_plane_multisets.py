from itertools import combinations_with_replacement
for q,L,minbt,slack,expected in [(8,34,8,4,0),(4,39,9,8,1),(4,38,9,4,1)]:
 V=[]
 for x in range(2,14,2):
  for y in range(1,14-x,2):
   if 2*L-46<=x*y<=46:
    z=y if y%4==3 else -y
    p=(x*x-4*(x%4==2))*(z-3)*(z+1)//512
    V.append((x,y,p,z))
 R=[]
 for a in combinations_with_replacement(V,q-1):
  x,y,p,z=zip(*a)
  if sum(p)>slack or (18+sum(x))%q or (31+sum(y))%q or (46+sum(u*v for u,v in zip(x,y)))%q:continue
  if sum(u!=v for u,v in zip(y,z)) not in (0,q//2):continue
  b,t,e=(18+sum(x))//q,(31+sum(y))//q,(46+sum(u*v for u,v in zip(x,y)))//q
  if min(b,t)<minbt or e<L:continue
  R.append((a,b,t,e))
 print(q,L,slack,len(R),R)
 assert len(R)==expected
 if (q,L)==(4,39):assert R==[(((6,7,2,7),)*3,9,13,43)]
print('PASS')
