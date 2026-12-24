"""Lower bounds from outcome-independent comparison openings.
If the two children of a comparison are isomorphic, the optimal cost of
the parent is at most one plus the optimal cost of either child. Thus
starting at the antichain, t such comparisons leave a state with cost
at least the published antichain lower bound minus t. General n,k.
Deduplicate states by invariant buckets + exact isomorphism.
"""
import json,time,collections
from itertools import combinations
from projection_bound import add,below,TABLE,bits
from disk_oracle import iso,degree_key

class Openings:
 def __init__(self,n):
  self.n=n
  self.buckets=collections.defaultdict(list)
  self.add((0,)*n,0,[])
 def add(self,P,t,path):
  bucket=self.buckets[degree_key(P,0)]
  if any(iso(P,Q) for Q,_,_ in bucket):return False
  bucket.append((P,t,path))
  return True
 def lookup(self,P,k):
  for Q,t,path in self.buckets.get(degree_key(P,0),()):
   if iso(P,Q):return TABLE[len(P)][min(k,len(P)+1-k)-1]-t
  return None
 def generate(self,depth):
  frontier=[((0,)*self.n,0,[])]
  for t in range(1,depth+1):
   nxt=[]
   for P,_,path in frontier:
    B=below(P)
    # Avoid equivalent choices by comparing each pair's two children
    # against the same global exact-isomorphism bucket.
    for x,y in combinations(range(self.n),2):
     if (P[x]|B[x])>>y&1:continue
     A=add(P,x,y);C=add(P,y,x)
     if degree_key(A,0)!=degree_key(C,0):continue
     if not iso(A,C):continue
     pp=path+[(x,y)]
     if self.add(A,t,pp):nxt.append((A,t,pp))
   frontier=nxt
   print(self.n,t,len(frontier),sum(map(len,self.buckets.values())),flush=True)
   if not frontier:break
 def save(self,path):
  with open(path,'w') as f:json.dump([r for v in self.buckets.values() for r in v],f)
 @classmethod
 def load(cls,path,n):
  O=cls(n)
  for P,t,path in json.load(open(path)):
   O.add(tuple(P),t,path)
  return O

def audit(n,path):
 data=json.load(open(path));hits=0
 for P,t,steps in data:
  Q=(0,)*n
  assert len(steps)==t
  for x,y in steps:
   A=add(Q,x,y);C=add(Q,y,x)
   assert iso(A,C)
   Q=A
  assert tuple(P)==Q
  hits+=1
 return hits

if __name__=='__main__':
 import sys
 n=int(sys.argv[1]);depth=int(sys.argv[2]);t=time.time()
 O=Openings(n);O.generate(depth);fn=f'symmetric-{n}.json';O.save(fn)
 print('audited',audit(n,fn),'elapsed',round(time.time()-t,2),flush=True)
