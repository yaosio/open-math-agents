"""Independent direct ternary enumeration of private-helper reservations.
Compare inverse phase test against direct forward computation.
"""
from itertools import product
from generate_rare_collisions_linear import make,free,key
from generate_nohead import normalized_nohead
from match_sparse_all_private import reserved,phases
import sys,json,time
P=json.load(open('rare_collision_patterns.json'))
for N in map(int,sys.argv[1:]):
 start=time.monotonic()
 pairs={p for pat in P for p in make(pat,N)}
 E=normalized_nohead(N)|{a for _,f,g in pairs for a in(f,g)}
 private=set();normseen=set()
 for w in product(range(3),repeat=N):
  r=(-sum(w))%N
  s=w[r:]+tuple(x+1 for x in w[:r]);mean=sum(s)//N
  v=tuple((a+1-mean)%5 for a in s)
  if v in normseen:continue
  normseen.add(v)
  if key(v) in E:continue
  for b in set(range(5))-set(v[1:]):
   u=(b,)+v[1:]
   if free(u):private.add(key(u))
 helpers=set()
 for d in E:
  for w in phases(d):
   for a in range(5):
    u=(a,)+w[1:]
    if free(u):helpers.add(key(u))
 for h in helpers:
  assert reserved(h,E)==(h in private),(h,N)
 print(N,'direct private helpers',len(private),'candidate reservation checks',len(helpers),'blocked',len(private&helpers),'seconds',round(time.monotonic()-start,3),flush=True)
