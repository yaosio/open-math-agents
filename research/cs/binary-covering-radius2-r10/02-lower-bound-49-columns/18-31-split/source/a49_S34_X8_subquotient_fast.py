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

def subq(B,T,e):
 # child quotient size8, low half majority 7 X points, high half minority1.
 # We choose the affine character constant to enforce this on the common simplex.
 results=set()
 Trows=[]
 for t in product(*(range(v+1) for v in T)):
  if not 1<=t[0]<=T[0]-7:continue
  tt=tuple(T[i]-t[i]for i in range(4))+t
  Trows.append((t[0],tt,fw8(tt)))
 for b in product(*(range(v+1) for v in B)):
  if not 1<=b[0]<=B[0]-7:continue
  bb=tuple(B[i]-b[i]for i in range(4))+b
  xb=fw8(bb)
  for t0,tt,yt in Trows:
   if any(abs(x)+abs(y)>13 or abs(x*y)>46 for x,y in zip(xb[1:],yt[1:])):continue
   c=tuple(sum(bb[j]*tt[j^i]for j in range(8))-64 for i in range(8))
   if any(v<0 for v in c) or c[0]<28 or c[4]<7:continue
   results.add((b[0]-1,t0-1,c[0],c[4]))
 return results

def fw8(a):return tuple(sum(v*(-1 if (i&j).bit_count()%2 else 1)for j,v in enumerate(a))for i in range(8))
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

 if h==Hs[0]:
  import itertools
  reps={min((tuple(B[i]for i in (0,)+p),tuple(T[i]for i in (0,)+p),tuple(e[i]for i in (0,)+p))for p in itertools.permutations((1,2,3))) for B,T,e in out}
  for B,T,e in sorted(reps):
   res=subq(B,T,e)
   rows={(a,b)for a,b,_,_ in res}
   sums={(0,0)}
   for _ in range(8):sums={(a+c,b+d)for a,b in sums for c,d in rows}
   good=[(a,b)for a,b in sums if 3*(B[0]-8)<=a<=7*(B[0]-8) and a%2==(B[0]-8)%2 and 3*(T[0]-8)<=b<=7*(T[0]-8) and b%2==(T[0]-8)%2]
   print(B,T,e,'subq',len(res),'root minor extra',sorted(rows),'good sums',good,flush=True)
