"""Exact sign-profile and r4 (8^6) support obstruction."""
from itertools import combinations,combinations_with_replacement
from collections import Counter
from math import isqrt
for r in range(1,5):
 q=1<<r;C=Counter()
 for b in range(1<<(q-1)):
  raw=[48+16*sum((-1)**((b>>(t-1)&1)^((x&t).bit_count()&1))for t in range(1,q))for x in range(q)]
  if min(raw)>=0 and all(x%q==0 for x in raw):
   C[tuple(sorted((x//q for x in raw),reverse=True))]+=1
 print(r,C)
P=set();unique=[]
for r in range(3,7):
 base=(0,)+tuple(1<<i for i in range(r));avail=[x for x in range(1<<r)if x not in base]
 R=Counter()
 for c in combinations(avail,8-len(base)):
  S=base+c;d=len({a^b for a,b in combinations(S,2)})
  s=sum(sum((-1)**((a&t).bit_count()&1)for a in S)!=0 for t in range(1<<r))*(1<<(6-r))-1
  R[d,s]+=1;P.add((d,s))
  if (d,s)==(28,28):unique.append(S)
 print('fiber rank',r,R)
assert unique==[(0,1,2,4,8,16,32,63)]
C=[z for z in combinations_with_replacement(sorted(P),6)if sum(x[0]for x in z)==63 and sum(x[1]for x in z)<=63]
print('feasible six fiber support counts',C)
assert C==[((7,7),)*5+((28,28),)]
D={x for x in range(1,64)if x.bit_count() in(3,4)}
S=set()
for p in combinations(D,3):
 z={0}
 for a in p:z|={a^x for x in z}
 if len(z)==8 and z-{0}<=D:S.add(frozenset(z-{0}))
print('subspaces',len(S));nodes=0
def rec(T):
 global nodes;nodes+=1
 if not T:return True
 x=min(T,key=lambda x:sum(x in s and s<=T for s in S))
 return any(rec(T-s)for s in S if x in s and s<=T)
assert not rec(D)
print('no exact cover; nodes',nodes)
print('r5 discriminant valid c',[(c,isqrt(c*c-4*c+128))for c in range(-32,33,4)if isqrt(c*c-4*c+128)**2==c*c-4*c+128])
# Exact spectrum moment system for 15 distinct nonzero directions
sol=[]
for x0 in range(64):
 for x3 in range(64-x0):
  for x4 in range(64-x0-x3):
   for x15 in range(64-x0-x3-x4):
    rem=63-x0-x3-x4-x15
    a=465-3*x3-4*x4-15*x15-7*rem
    if a%5:continue
    x12=a//5;x7=rem-x12
    if min(x12,x7)<0:continue
    if 9*x3+16*x4+49*x7+144*x12+225*x15!=3615:continue
    if x0+x4+x12 not in [0,32]:continue
    sol.append((x0,x3,x4,x7,x12,x15))
print('15-direction moment solutions',sol)
assert sol==[(0,0,0,60,0,3)]
