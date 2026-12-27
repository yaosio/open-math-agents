from itertools import permutations
from math import factorial,comb
from collections import Counter
for w in (4,6,8,10):
 z=10-w;rel=((1<<w)-1)<<z;X={0};B=[]
 for x in range(1,512):
  if (x&rel).bit_count()%2==0 and x not in X:
   B.append(x);X|={a^x for a in X}
 assert len(B)==8
 coord=lambda m:sum(((m&b).bit_count()%2)<<i for i,b in enumerate(B))
 D={coord(1<<i)for i in range(10)};assert len(D)==10
 rep={coord(m):m for m in range(1024)if m.bit_count()%2};assert len(rep)==256
 for k in [2,3]:
  seen=set();total=0;n=0
  for l in open(f'a50-t10-rank8-smallS{w}-{k}.out'):
   *p,mult=map(int,l.split());assert len(p)==k and len(set(p))==k and not set(p)&D
   rows=[rep[v]for v in p];cols=[sum(((v>>i)&1)<<j for j,v in enumerate(rows))for i in range(10)]
   sig=lambda a: (tuple(sorted(a[:z])),tuple(sorted(a[z:])))
   S=sig(cols);canon=S;stab=0;combprod=1
   for group in S:
    for cnt in Counter(group).values():combprod*=factorial(cnt)
   for perm in permutations(range(k)):
    c=[sum(((a>>i)&1)<<j for j,i in enumerate(perm))for a in cols]
    for u in range(1<<k):
     s=sig(c[:z]+[x^u for x in c[z:]])
     canon=min(canon,s)
     if s==S:stab+=combprod
   assert canon not in seen;seen.add(canon)
   assert factorial(z)*factorial(w)==stab*mult
   total+=mult;n+=1
  assert total==comb(246,k);print('PASS',w,k,n,total)
