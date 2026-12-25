"""General causal chain feedback-set upper bounds for unary planning.
A completed excursion is injectively assigned a dependent later move;
the resulting chains follow literal dependency arcs and end at distinct
final literals. If every directed walk from p back to p uses some vertex
of F (p not in F), an occurrence of p can be charged to a later occurrence
in F before the next p; final uncharged p must reach its chain terminal
in the graph with F removed. Thus c_p <= sum_{q in F} c_q + T(R_{G-F}(p)).
Add c_p <= c_mate + T(p), and derive affine terminal certificates.
"""
from itertools import combinations
from pathlib import Path
from functools import lru_cache
import sys
def constraints(A,n=7,maxF=2):
 m=2*n;full=(1<<m)-1;E=[0]*m
 for p,e in A:E[p]|=1<<e
 out=[[]for _ in range(m)]
 for k in range(maxF+1):
  for F in combinations(range(m),k):
   mask=sum(1<<q for q in F);R=[0 if mask>>p&1 else E[p]&~mask for p in range(m)]
   for q in range(m):
    if mask>>q&1:continue
    B=1<<q;z=R[q]
    for p in range(m):
     if R[p]&B:R[p]|=z
   for p in range(m):
    if not(mask>>p&1)and not(R[p]>>p&1):out[p].append((F,R[p]|1<<p))
 for p in range(m):out[p].append(((p^1,),1<<p))
 return out
def bound(C,term=None,cap=23,n=7,cert=False):
 m=2*n;b=[cap]*m
 coef=[[0]*m for _ in range(m)];constant=[cap]*m
 def weight(mask):return (mask&term).bit_count()if term is not None else sum(bool(mask>>(2*i)&3)for i in range(n))
 W=[[(F,T,weight(T))for F,T in z]for z in C]
 for _ in range(m*cap):
  change=False
  for p in range(m):
   for F,T,w in W[p]:
    z=w+sum(b[q]for q in F)
    if z>=b[p]:continue
    b[p]=z;change=True
    if cert:
     constant[p]=sum(constant[q]for q in F)
     coef[p]=[sum(coef[q][j]for q in F)+(T>>j&1)for j in range(m)]
  if not change:break
 if cert:return sum(b),sum(constant),[sum(a[j]for a in coef)for j in range(m)]
 return sum(b)
def maxbound(C,n=7,cap=23):
 # Exact cutting-plane eval of terminal choices; every added affine bound
 # is valid for all assignments, rather than certifying just one.
 upper=[2*n*cap]*(1<<n);calls=0;terminals=[sum(1<<(2*j+(s>>j&1))for j in range(n))for s in range(1<<n)]
 def add(term):
  nonlocal calls
  v,c,a=bound(C,term,cap,n,True);calls+=1
  for s,T in enumerate(terminals):upper[s]=min(upper[s],c+sum(a[j]for j in range(2*n)if T>>j&1))
  return v
 add(None)
 while True:
  t=max(range(1<<n),key=upper.__getitem__)
  if upper[t]<51:return upper[t],calls
  v=add(terminals[t])
  if v>=51:return v,calls
# A returned value>=51 is an unresolved terminal assignment, not maximum.
if __name__=='__main__':
 for f in sys.argv[1:]:
  A=[tuple(map(int,l.split()))for l in Path(f).read_text().splitlines()]
  for k in (0,1,2):
   C=constraints(A,7,k);b=bound(C);v,c=maxbound(C)
   print(f,'feedback max',k,'constraints',sum(map(len,C)),'coarse',b,'threshold bound result',v,'affine calls',c,flush=True)
