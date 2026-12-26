#!/usr/bin/env python3
"""One linear subspace U and 3 further 8-fibers: exact graph normal forms."""
import time,collections,itertools,json
def dif(P):return sum(1<<d for d in {x^y for x,y in itertools.combinations(P,2)})
def canonical(P):return min(tuple(sorted(x^p for x in P)) for p in P)
rest=[3,5,6,7]
t=time.time()
for m in range(1,16):
 f=[0]*8
 for i,x in enumerate(rest):f[x]=m>>i&1
 F=tuple(x+8*f[x] for x in range(8));fd=dif(F)
 # normalized f graph with f(ei)=0 and nonzero residual of rank1; exact all rank4.
 # Candidate g graph g(0)=0 with pairwise difference avoidance.
 C={}
 def rec(x,T,gd):
  if x==8:
   if gd.bit_count()>7:C[canonical(T)]=gd
   return
  for y in range(8):
   p=x+8*y; ds=[p^q for q in T]
   if any(fd>>d&1 for d in ds):continue
   new=gd
   for d in ds:new|=1<<d
   # need third nonlinear support >=13 plus fixed vertical 7
   if new.bit_count()+fd.bit_count()+13+7>63:continue
   rec(x+1,T+[p],new)
 rec(1,[0],0)
 candidates=list(C.items());counts=collections.Counter(d.bit_count() for _,d in candidates)
 print('f',m,'fd',fd.bit_count(),'g classes',len(C),'counts',counts,'secs',time.time()-t,flush=True)
 # if possible find all nonlinear complementary pair combinations
 found=[]
 for (g,gd),(h,hd) in itertools.combinations(candidates,2):
  if len({x^y for x in g for y in h})>=48:found.append((g,h))
 print('companions',len(found),flush=True)
 if found:
  print('first',F,*found[0],flush=True)
  json.dump({'f':F,'pairs':found},open(f'radius2/agent-seven-linear-rank4-comp-{m}.json','w'))
