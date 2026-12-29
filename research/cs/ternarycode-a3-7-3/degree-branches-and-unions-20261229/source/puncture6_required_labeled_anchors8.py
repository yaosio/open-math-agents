"""Lift each canonical unmarked seven-star to every possible missing trit
(up to global nonzero color swap). Every 100-code contains one such
8-word anchor after isometries. Further quotient by all root-star
automorphisms that preserve the projected support (using oriented
shared-port triangle normalizations).
"""
from itertools import combinations,permutations,product
from collections import Counter,deque
import json
F=list(product(range(3),repeat=6))
def ix(w):return sum(a*3**(5-j) for j,a in enumerate(w))
def d(x,y):return sum(a!=b for a,b in zip(F[x],F[y]))
def normalizers(V):
 S=set(V);out=set()
 for x,y in combinations(V,2):
  a,b=F[x],F[y];co=[j for j in range(6) if a[j] and a[j]==b[j]]
  if len(co)!=1:continue
  j=co[0];i=next(k for k in range(6) if a[k] and k!=j);l=next(k for k in range(6) if b[k] and k!=j)
  rr=[k for k in range(6) if k not in (j,i,l)]
  for aa,bb in ((i,l),(l,i)):
   for pp in permutations(rr):
    p=(j,aa,bb,*pp)
    sg0=(a[j],a[i] if aa==i else b[l],b[l] if bb==l else a[i])
    for ss in product((1,2),repeat=3):
     sg=sg0+ss
     W=tuple(ix(tuple(F[z][k]*sg[t]%3 for t,k in enumerate(p))) for z in V)
     if set(W)==S:out.add(tuple(V.index(w) for w in W))
 return out
anchors=[];hist=Counter();raw=0;quot=0;maxauto=0
for line in open('/tmp/a373-required-unmarked-stars8.txt'):
 V=sorted(map(int,line.split()));E=[(i,j) for i,j in combinations(range(8),2) if d(V[i],V[j])==2]
 A=[]
 for c in product((1,2),repeat=8):
  if c[0]!=1 or any(c[i]==c[j] for i,j in E):continue
  A.append(c)
 raw+=len(A);aut=normalizers(V);assert aut;maxauto=max(maxauto,len(aut));S=set()
 for c in A:
  reps=[]
  for g in aut:
   q=[0]*8
   for i,j in enumerate(g):q[j]=c[i]
   if q[0]==2:q=[3-v for v in q]
   reps.append(tuple(q))
  S.add(min(reps))
 hist[len(S)]+=1;quot+=len(S)
 for c in sorted(S):
  W=[0]+[3*x+y for x,y in zip(V,c)]
  assert all(sum((x//3**j)%3!=(y//3**j)%3 for j in range(7))>=3 for x,y in combinations(W,2))
  anchors.append(W)
print('unmarked stars',sum(hist.values()),'labeled before/after automorphisms',raw,quot,'hist',dict(sorted(hist.items())),'maxauto',maxauto)
json.dump(anchors,open('/tmp/a373-required-labeled-anchors8.json','w'))
