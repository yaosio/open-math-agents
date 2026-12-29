"""Exact count of occupancy-feasible 100-subsets of a projection pool; weighted deletion covering."""
from projected_ball_prune import *
from math import comb
import json,sys
def count(P,limit=2000000):
 n=len(P);k=n-100;U=set(P);bits={x:1<<i for i,x in enumerate(P)};allmask=(1<<n)-1
 def mask(S):return sum(bits[x] for x in S&U)
 C=[]
 for c in range(243):
  z=B[c]&U;d=len(z)-9
  if d>0:C.append((mask(z),0,d))
  if c in U:
   z=N[c]&U;d=len(z)-4
   if d>0:C.append((mask(z),bits[c],d))
 # (ordinary deletion mask, optional center deletion fully satisfies, need)
 C=list(set(C));nodes=0;cache={};t=time.monotonic()
 def rec(D,A):
  nonlocal nodes
  nodes+=1
  if nodes>limit:raise TimeoutError
  left=k-D.bit_count()
  if left<0 or left>A.bit_count():return 0
  active=[];forced=0
  for s,c,h in C:
   if c&D:continue
   r=h-(s&D).bit_count()
   if r<=0:continue
   u=s&A;v=c&A
   if not v and u.bit_count()<r:return 0
   if r>left and not v:return 0
   if not v and u.bit_count()==r:forced|=u
   elif v and (u.bit_count()<r or r>left):forced|=v
   else:active.append((u,v,r))
  if forced:return rec(D|forced,A&~forced)
  if not active:return comb(A.bit_count(),left)
  if left==0:return 0
  # greedy disjoint lower bound with center optional = one deletion
  lb=0;seen=0
  for u,v,r in sorted(active,key=lambda x:(x[0]|x[1]).bit_count()/(1 if x[1] else x[2])):
   z=u|v
   if z&seen:continue
   seen|=z;lb+=1 if v else r
  if lb>left:return 0
  relevant=0
  for u,v,r in active:relevant|=u|v
  # Memoize residual constraints and remaining count, accounting for free choices exactly at terminal.
  key=(left,A,tuple(sorted(active)))
  if key in cache:return cache[key]
  u,v,r=min(active,key=lambda x:((x[0]|x[1]).bit_count()/(1 if x[1] else x[2]),(x[0]|x[1]).bit_count()))
  q=u|v
  cand=[1<<i for i in range(n) if q>>i&1]
  x=max(cand,key=lambda x:sum((r if v&x else int(bool(u&x))) for u,v,r in active))
  R=rec(D|x,A&~x)+rec(D,A&~x)
  if len(cache)<200000:cache[key]=R
  return R
 try:v=rec(0,allmask)
 except TimeoutError:v=None
 return v,nodes,len(C),time.monotonic()-t
if __name__=='__main__':
 for i,r in sorted(enumerate(json.load(open('/tmp/a373-projection-union-align.json'))),key=lambda z:len(z[1]['union'])):
  if len(r['union'])>110:continue
  v,n,c,t=count(r['union'],int(sys.argv[1]));print(i,len(r['union']),'raw',comb(len(r['union']),100),'survivors',v,'nodes',n,'constraints',c,'seconds',t,flush=True)
