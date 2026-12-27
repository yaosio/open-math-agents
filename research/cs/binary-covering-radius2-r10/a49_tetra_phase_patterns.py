"""Safe normal form for restriction of quadratic phase to R=K^perp(dim7)."""
from itertools import combinations
import json,collections
K=8
def subspaces(n):
 S={frozenset([0])}
 for _ in range(n):
  S|={frozenset(set(L)|{x^a for a in L})for L in list(S) for x in range(1,2**n)if x not in L}
 return sorted(S,key=lambda L:(len(L),sorted(L)))
S=subspaces(3);assert len(S)==16
def q(h,u):
 m=[u&1,(u>>1)&1,(u>>2)&1,((u&1)>0 and (u&2)>0),((u&1)>0 and (u&4)>0),((u&2)>0 and (u&4)>0)]
 return sum(((h>>i)&1)*v for i,v in enumerate(m))%2
H=[[q(h,u)for u in range(8)]for h in range(64)]
out=set();stats=collections.Counter();weights={448,480,496,512,528,544,576}
for s in range(4): # rank 2s on dim7
 d=7-2*s
 for L in S:
  rank=3-(len(L).bit_length()-1)
  if rank>d:continue
  # Nondegenerate rank0 only plus type; rank>0 both.
  for eps in ([1]if s==0 else [1,-1]):
   for coset in {frozenset(x^u for x in L)for u in range(8)}:
    # for alpha=0: coset containing0, otherwise nonzero coset.
    for h in H:
     v=tuple(64-eps*((-1)**h[u])*(1<<(6-s))if u in coset else 64 for u in range(8))
     if sum(v)in weights:out.add(v);stats[(s,len(coset))]+=1
# If alpha outside image, every coset balanced. This needs rad dim≥1, which can occur.
out.add((64,)*8)
print('patterns',len(out),'weights',collections.Counter(map(sum,out)))
with open('a49-tetra-phase-patterns.txt','w')as f:
 for v in sorted(out):print(*v,file=f)
