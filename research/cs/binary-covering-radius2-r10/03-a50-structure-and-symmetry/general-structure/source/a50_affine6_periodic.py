from itertools import combinations,product
from collections import Counter
base=[0,1,2,4,8,16];other=[x for x in range(32) if x not in base]
planes={tuple(sorted([a,b,a^b]))for a,b in combinations(range(1,32),2)}
H=Counter()
for a,b in combinations(other,2):
 T=base+[a,b];D={x^y for i,x in enumerate(T)for y in T[:i]}
 L=[P for P in planes if not D.intersection(P)]
 if L:
  S={0}
  for P in L:
   for p in P:S|={x^p for x in S}
  assert len(S)<=16
  H[len(L),len(S)]+=1
assert H=={(2,8):90,(6,16):10}
print('rank-five eight-point normalizations: tiler count, span order',H)
for hist in [(4,4,4,4,4,4,5,5),(4,4,4,4,4,4,4,6)]:
 keep=[]
 for b in product(*[(0,n)if n==4 else range(n+1)for n in hist]):
  ok=True
  for d in range(1,8):
   n0=n1=0
   for i in range(8):
    j=i^d
    if i>=j:continue
    n0+=b[i]*b[j]+(hist[i]-b[i])*(hist[j]-b[j])
    n1+=b[i]*(hist[j]-b[j])+(hist[i]-b[i])*b[j]
   if min(n0,n1)<32:ok=False;break
  if ok:keep.append(b)
 assert not keep
 print(hist,'surviving counts',len(keep))
