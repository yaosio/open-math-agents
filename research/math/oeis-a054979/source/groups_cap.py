from conflict_cap import *
from functools import lru_cache
import sys,time
from math import prod
def optimize(t,limit):
 D,V,fs,_=run(t)
 m={p:max(ds.values()) for p,ds in D.items()}
 # use rational normalized options for proof; optimize float then exact replay
 fset={frozenset(f) for f in fs}
 fl=list(fset)
 involved=defaultdict(list)
 for f in fl:
  for p,a in f:involved[p].append(f)
 @lru_cache(None)
 def score(group):
  base={p for p in group}
  relevant=set(f for p in group for f in involved[p] if all(q in base for q,a in f))
  best=0.0
  opt=[[(p,a,float(v/m[p])) for a,v in D[p].items()] for p in group]
  for tup in product(*opt):
   w=prod(x[2] for x in tup)
   if w<=best:continue
   st=frozenset((p,a) for p,a,_ in tup)
   if not any(f<=st for f in relevant):best=w
  return best
 owner={p:(p,) for p in V}; groups=set(owner.values())
 # score each candidate merge per round; prioritize significant bound reductions
 while True:
  best=1.0; merge=None
  seen=set()
  for f in fl:
   G=frozenset(owner[p] for p,a in f)
   if len(G)<2 or G in seen:continue
   seen.add(G)
   u=tuple(sorted(p for g in G for p in g))
   if len(u)>limit:continue
   old=prod(score(g) for g in G)
   new=score(u)
   if new/old<best-1e-14:best=new/old;merge=G,u
  if merge is None:break
  G,u=merge;groups-=G;groups.add(u)
  for p in u:owner[p]=u
  # invalidate older score cache? remain valid
 print('group sizes',sorted([len(g) for g in groups if len(g)>1],reverse=True),'cache',score.cache_info(),flush=True)
 # Exact independently enumerate groups
 allp={p for g in groups for p in g}
 out=F(1)
 for p,v in m.items():
  if p not in allp:out*=v
 for g in groups:
  s=set(g);relevant=set(f for p in g for f in involved[p] if all(q in s for q,a in f))
  best=F(0)
  for tup in product(*(D[p].keys() for p in g)):
   st=frozenset(zip(g,tup))
   if any(f<=st for f in relevant):continue
   best=max(best,prod(D[p][a] for p,a in st))
  out*=best
 cap=out*F(2*(t-1),2*(t-1)-1)*(1+F(1,2**114))
 a=int(log(2/float(cap))/log1p(1/t))
 lam=F(t+1,t)
 while cap*lam**a>=2:a-=1
 while cap*lam**(a+1)<2:a+=1
 print('EXACT bound',a,'cap',float(cap),flush=True)
 return D,groups,fs,a,cap
if __name__=='__main__':
 t=int(sys.argv[1]); limit=int(sys.argv[2]); D,G,fs,a,cap=optimize(t,limit)
 if len(sys.argv)>3:
  import json
  with open(sys.argv[3],'w') as f:json.dump({'cutoff':t,'groups':sorted(sorted(g) for g in G if len(g)>1),'nominal_excluded_through':a},f,indent=2)
