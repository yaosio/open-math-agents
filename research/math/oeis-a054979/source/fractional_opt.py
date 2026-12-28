"""Heuristic LP selects overlapping groups; exact independent verifier validates all weights."""
from conflict_cap import *
from math import prod,log
from itertools import product
from collections import defaultdict
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
import json,sys
def optimize(t, paths, denom=60):
 D,V,fs,_=run(t)
 mx={p:max(ds.values()) for p,ds in D.items()}
 pool=set(tuple(sorted(p for p,a in f)) for f in fs)
 orig=[]
 for path in paths:
  cert=json.load(open(path))
  for g in cert['groups']:
   G=tuple(sorted(g));orig.append(G);pool.add(G)
 # Cross-clause local variations around the preexisting groups.
 adj={p:set() for p in V}
 for f in fs:
  for (p,a),(q,b) in combinations(f,2): adj[p].add(q);adj[q].add(p)
 for g in (orig if len(paths)>1 else []):
  G=set(g); neigh=set.union(*(adj.get(p,set()) for p in g))-G
  for p in neigh:
   if len(G)<12:pool.add(tuple(sorted(G|{p})))
   # keep one or two overlapping alternatives near the fullest groups
   if len(G)>=5:
    for q in sorted(G,key=lambda q:float(mx[q]))[:2]:
     pool.add(tuple(sorted((G-{q})|{p})))
 fsset={frozenset(f) for f in fs};inc=defaultdict(list)
 for f in fsset:
  for p,a in f:inc[p].append(f)
 def score(g):
  G=set(g)
  rel=set(f for p in G for f in inc[p] if all(v in G for v,a in f))
  best=0.
  opts=[[(p,a,float(v/mx[p])) for a,v in D[p].items()] for p in g]
  for items in product(*opts):
   z=prod(x[2] for x in items)
   if z<=best:continue
   s=frozenset((p,a) for p,a,w in items)
   if not any(f<=s for f in rel):best=z
  return -log(best)
 print('candidate groups',len(pool),flush=True)
 C=[]; vals=[]
 for g in sorted(pool,key=lambda x:(len(x),x)):
  if len(g)>12:continue
  v=score(g)
  if v>1e-12:C.append(g);vals.append(v)
 print('positive groups',len(C),flush=True)
 ps=sorted(V); ids={p:i for i,p in enumerate(ps)}
 row=[];col=[]
 for j,g in enumerate(C):
  for p in g:row.append(ids[p]);col.append(j)
 A=csc_matrix((np.ones(len(row)),(row,col)),shape=(len(ps),len(C)))
 out=linprog(-np.array(vals),A_ub=A,b_ub=np.ones(len(ps)),bounds=(0,None),method='highs')
 assert out.success
 print('LP reward',-out.fun,'nonzero fractional groups',sum(out.x>1e-8),flush=True)
 used=defaultdict(int);res=[]
 for j in sorted(range(len(C)),key=lambda j:out.x[j],reverse=True):
  # round near exact rational down; reserve to enforce per-prime bound
  w=min(int(out.x[j]*denom+1e-7),*(denom-used[p] for p in C[j]))
  if w:
   res.append([w,list(C[j])])
   for p in C[j]:used[p]+=w
 cap=prod(float(v) for v in mx.values())*prod(np.exp(-vals[j]*w/denom) for w,g in res for j in [C.index(tuple(g))])
 cap*=2*(t-1)/(2*(t-1)-1)
 print('heuristic bound',int(log(2/cap)/log1p(1/t)),flush=True)
 return {'cutoff':t,'denominator':denom,'weighted_groups':res}
if __name__=='__main__':
 t=int(sys.argv[1]);dst=sys.argv[2];res=optimize(t,sys.argv[3:]);json.dump(res,open(dst,'w'),indent=2)
