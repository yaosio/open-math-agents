"""Exact 81-case joint projection over three independent exceptional characters.
r=0, z=0, cap3, D=101, R=272, n7=3, normalized origin belongs to A.
"""
from itertools import product
from astra_rank_bounds_cap16_rmweights import rmweight
from collections import Counter
def inv(vals):
 out=[]
 for p in range(8):
  x=sum(v*(1-2*((p&u).bit_count()%2))for u,v in enumerate(vals))
  if x%8:return None
  out.append(x//8)
 return out
bad=Counter();live=[]
for other in product((1,-3,5),repeat=4):
 t=[25,-7,-7,other[0],-7,other[1],other[2],other[3]]
 A=inv([2*v for v in t]);T=inv([101]+[(2*v*v-24)//2 for v in t[1:]])
 if A is None or T is None:bad['nonintegral']+=1;continue
 A[0]-=1
 cells=[]
 for p in range(8):
  N=128-int(p==0)
  a=A[p];q=T[p];base=4*(4-2*p.bit_count())
  if min(a,q)<0 or max(a,q)>N:break
  possible=set()
  for x in range(max(0,a+q-N),min(a,q)+1):
   counts=[N-a-q+x,a-x,q-x,x]
   vals=[base,base+64,base-64,base]
   if any(n and (abs(h)>272 or not rmweight((272+h)//2,9,3) or not rmweight((272-h)//2,9,3))for n,h in zip(counts,vals)):continue
   possible.add(sum(n*h*h for n,h in zip(counts,vals)))
  if not possible:break
  cells.append(possible)
 if len(cells)<8:bad['empty cell']+=1;continue
 target=1024*272-272*272
 # exact aggregate squared Walsh norm
 acc={0}
 for S in cells:acc={a+b for a in acc for b in S if a+b<=target}
 if target not in acc:bad['energy']+=1;continue
 live.append((other,A,T))
print('81 cases',bad,'live',len(live))
for x in live:print(x)
