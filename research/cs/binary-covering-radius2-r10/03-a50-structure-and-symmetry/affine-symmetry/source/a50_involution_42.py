from itertools import combinations
from collections import Counter
import json
# y1=1; normalized 4-block core x={0,2,4,8} (affine independent mod y1).
A=[0,2,4,8];a=1
gen=[]
# simplex permutations in span(2,4,8)
for j in range(1,3):gen.append([x^(((x>>j^x>>(j+1))&1)*((1<<j)|(1<<(j+1))))for x in range(32)])
gen.append([x^(2 if ((x>>2)&3).bit_count()%2 else 0)for x in range(32)])
# freely map complementary e4 to e4+v, v in span(2,4,8)
for j in range(1,4):gen.append([x^((x>>4&1)<<j)for x in range(32)])
# y1 shears, within-core representatives may flip by y1
for j in range(1,5):gen.append([x^(x>>j&1)for x in range(32)])
H={(b,min(q,q^b))for b in range(2,32)for q in range(1,32)if q!=b}
R=[]
for b,q in sorted(H):
 if (b,q)not in H:continue
 H.remove((b,q));Q=[(b,q)]
 for u,v in Q:
  for g in gen:
   z=(g[u],min(g[v],g[v]^g[u]))
   if z in H:H.remove(z);Q.append(z)
 R.append((b,q,len(Q)))
print('marked core-pair orbits',R,'mass',sum(x[2]for x in R))
records=[]
for k,(b,q,mass)in enumerate(R):
 allowed=({x^y^t for i,x in enumerate(A)for y in A[:i]for t in (0,a)}|{q,q^b})-{a,b}
 L=[]
 for M in combinations(sorted(allowed),10):
  Y=[a]*4+[b]*2+[x for x in range(1,32)if x not in M and x not in (a,b)]
  assert len(Y)==25
  c=Counter(x^y for i,x in enumerate(Y)for y in Y[:i])
  if min(c[d]for d in range(1,32))>=8:L.append(Y)
 print(k,b,q,'allowed',len(allowed),'capacity profiles',len(L))
 if L:
  name=f'a50-invol5-42-{k}'
  with open(name+'-stage0.in','w')as f:
   for Y in L:print(*(v for y in Y for v in(y,0)),file=f)
  records.append(dict(m=6,base=A+[0,q],name=name,profiles=len(L)))
json.dump(records,open('a50-invol5-42-records.json','w'))
