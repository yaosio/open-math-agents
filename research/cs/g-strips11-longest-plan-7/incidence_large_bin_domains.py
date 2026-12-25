from incidence_large_bin_prefix import run,read
from collections import Counter
from math import prod
from itertools import product
import sys
def rowopts(e,B,cap):
 n=7
 vals=[sum(1<<x for x in q if x is not None)for q in product(*[[None]+[p for p in B if p//2==k]for k in range(n)if k!=e//2])]
 return [q for q in vals+[1<<(e^1)]if q.bit_count()<=cap]
def domains(B,Q,g,j):
 T={2*i+(g>>i&1)for i in range(7)}
 cap=[51]*14;lo=[0]*14
 base=[0]*14
 for i,x in enumerate(Q):
  if i==j:continue
  for e,ps in zip(B[i],x[0]):cap[e]=x[2][e][g];lo[e]=len(ps);base[e]=sum(1<<p for p in ps)
 # For big effect e, cap[e]<=cap[mate]+[e final].
 domains=[]
 for e in B[j]:
  maxm=cap[e^1]+int(e in T)
  minimum=int(e in T)
  # If opposite direction exists in fixed prefix, minimum count may >1,
  # but this is a lower bound on occurrences, not number of guards.
  vals=[q for q in rowopts(e,B[j],maxm)if q or not(minimum or lo[e^1]-int((e^1)in T)>0)]
  domains.append(vals)
 return base,domains,cap
if __name__=='__main__':
 for t,c,B in read('complement-rank3-bridgeless-n7.txt'):
  if t not in list(map(int,sys.argv[1:])):continue
  _,_,_,_,K=run(B);j=max(range(len(B)),key=lambda j:len(B[j]));counts=[]
  for Q,G in K:
   for g in G:
    base,D,cap=domains(B,Q,g,j)
    counts.append(prod(map(len,D)))
  print(t,'goal-prefixes',len(counts),'nonempty',sum(x>0 for x in counts),'raw upper summed boxes',sum(counts),'max',max(counts,default=0),'hist',Counter(len(str(x))for x in counts),flush=True)
