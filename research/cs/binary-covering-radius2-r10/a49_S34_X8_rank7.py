"""Exact rank7 quotient feasibility with excess histogram allocations."""
from itertools import product,combinations_with_replacement
from collections import Counter
import json
Hs=[v['h'] for v in json.load(open('a49-18-nonzero-colored-survivors.json'))['34'] if v['h'][6]]
Q=4
def comp(n,k):
 if k==1:yield (n,);return
 for x in range(n+1):
  for y in comp(n-x,k-1):yield (x,)+y
def fw(a):return tuple(sum(v*(-1 if (i&j).bit_count()%2 else 1) for j,v in enumerate(a))for i in range(Q))
def inv(a):
 aa=fw(a)
 if any(v<0 or v%Q for v in aa):return None
 return tuple(v//Q for v in aa)
def profiles(h):
 # e7 heavy root, D_X 28 other root sites at baseline 1 each; choose each extra heavy/medium shift on/off D_X, fill unit sites.
 E=[i+1 for i,c in enumerate(h)for _ in range(c)];E.remove(7)
 heavy=[v for v in E if v>1];ones=E.count(1)
 valid=set()
 for qs in product(range(Q),repeat=len(heavy)):
  rootheavy=qs.count(0)
  for k in range(rootheavy+1):
   mandatory=28-k
   if mandatory>ones:continue
   # k of root heavy shifts may belong to simplex difference set; all 28 must be covered.
   for left in comp(ones-mandatory,Q):
    arr=list(left);arr[0]+=7+mandatory
    for q,v in zip(qs,heavy):arr[q]+=v
    valid.add(tuple(arr))
 return valid
for h in Hs:
 P=profiles(h);n=0;out=[]
 for B0 in range(8,19):
  for tail in comp(18-B0,3):
   B=(B0,)+tail;x=fw(B)
   if any(v<4 or v>10 for v in x[1:]):continue
   for Y in product(*[[j for j in range(1,14-i,2) if 24<=i*j<=46] for i in x[1:]]):
    T=inv((31,)+Y)
    if T is None or T[0]<8:continue
    e=tuple(sum(B[j]*T[i^j]for j in range(Q))-128 for i in range(Q))
    if e not in P:continue
    if B0*T[0]>128+e[0]:continue
    n+=1;out.append((B,T,e))
 print(h,'possible e profiles',len(P),'quotient cases',n,'canonical',len({min((tuple(B[i]for i in (0,)+p),tuple(T[i]for i in (0,)+p),tuple(e[i]for i in (0,)+p))for p in __import__('itertools').permutations((1,2,3)))for B,T,e in out}))
 print(sorted(Counter((B[0],T[0],e[0])for B,T,e in out).items()))
