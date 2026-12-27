from itertools import product
from pathlib import Path
it=iter(map(int,Path('a50-t10-rank8-joint-options.in').read_text().split()))
roots=[]
for W in range(-16,17,2):
 R=(W*W-246)//2
 if (50+W)//2<20 or abs(R)>103 or (103+R)%2:continue
 roots.append((W,((103+R)//2,(103-R)//2),( (50+W)//2-20,(50-W)//2)))
assert next(it)==len(roots)
for r,(W,M,N) in enumerate(roots):
 g=int(W%4==0);assert next(it)==g
 assert tuple(next(it)for _ in range(4))==M+N
 for k in range(11):
  X=10-2*k
  for ga in (0,1):
   E=set()
   for a,b in product(range(-16,17,2),repeat=2):
    if a%4!=(0 if ga else 2)or b%4!=(0 if ga^g else 2):continue
    if (a+b)%2 or (a-b)%2:continue
    s=(a+b)//2-2*X;t=(a-b)//2
    if any(abs(x)>m or (x-m)%2 for x,m in zip((s,t),N)):continue
    p=(a*a-2*X*X-46)//2;q=(b*b-2*X*X-46)//2
    if (p+q)%2 or (p-q)%2:continue
    u=(p+q)//2;v=(p-q)//2
    if any(abs(x)>m or (x-m)%2 for x,m in zip((u,v),M)):continue
    E.add((u,v,s,t))
   n=next(it);V={tuple(next(it)for _ in range(4))for _ in range(n)}
   assert len(V)==n and E==V
 print('PASS root',r)
assert next(it,None) is None
