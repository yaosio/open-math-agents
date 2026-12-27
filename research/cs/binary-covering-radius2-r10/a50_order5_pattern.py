"""Exact multiplicity-mask capacity test for order5-invariant 50-sets."""
from collections import Counter
from itertools import combinations
M=range(1,16)
labels={m:[j for j in range(4) if m>>j&1] for m in M}
diff={(a,b):set(x^y for x in labels[a] for y in labels[b]) for a in M for b in M}
def cap(L):
 s=[0]*4;p=[0]*4
 for a in L:
  for d in diff[a,a]:s[d]+=1
 if min(s[1:])==0:return None
 for a,b in combinations(L,2):
  for d in diff[a,b]:p[d]+=1
 return [2*x+5*y for x,y in zip(s,p)]
def gen(H,L=[],m=1):
 if sum(H)==0:
  yield L;return
 for k in range(m,16):
  h=tuple(x-(k>>i&1)for i,x in enumerate(H))
  if min(h)>=0:yield from gen(h,L+[k],k)
for H in [(1,3,3,3),(2,2,2,4),(2,2,3,3)]:
 C=Counter();keep=[]
 for L in gen(H):
  C['patterns']+=1
  c=cap(L)
  if c is None:continue
  C['fixed']+=1
  if min(c)>=51:keep.append((L,c))
 print(H,C,'capacity survivors',len(keep))
 for x in keep[:30]: print(x)
from itertools import permutations
P=set()
for H in [(1,3,3,3),(2,2,2,4),(2,2,3,3)]:
 for L in gen(H):
  c=cap(L)
  if c is not None and min(c)>=51:
   P.add(min(tuple(sorted(sum(1<<p[i] for i in labels[m])for m in L))for p in permutations(range(4))))
assert len(P)==30
with open('a50-order5-patterns.in','w')as f:
 for L in sorted(P): print(len(L),*L,file=f)
