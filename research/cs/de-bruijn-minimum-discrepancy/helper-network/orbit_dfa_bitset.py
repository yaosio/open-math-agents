"""Exact image of regular languages under twisted cuts using a compact
reachability relation, witness reconstruction only on a positive collision.
Compare against the original tuple-carrying BFS on identical DFA pairs.
"""
from agent_square_orbit_automata import DFA
from itertools import product
from time import monotonic
from functools import lru_cache
class Relation:
 def __init__(self,A,B,q):
  self.A=A;self.B=B;self.N=len(B.states);self.a={s:i for i,s in enumerate(A.states)};self.b={s:i for i,s in enumerate(B.states)}
  self.adj=[]
  for s in A.states:
   for t in B.states:
    z=0
    for h,u in A.move[s].items():
     v=B.move[t].get((h+q)%A.k)
     if v is not None:z|=1<<(self.a[u]*self.N+self.b[v])
    self.adj.append(z)
 def idx(self,s,t):return self.a[s]*self.N+self.b[t]
 @lru_cache(None)
 def reach(self,i):
  # At least one symbol; a self-loop or a returning path can include i.
  seen=self.adj[i];pending=seen
  while pending:
   bit=pending&-pending;pending^=bit
   new=self.adj[bit.bit_length()-1]&~seen
   seen|=new;pending|=new
  return seen
 def hits(self,s,t,acceptA,acceptB):
  m=sum(1<<self.idx(a,b)for a in acceptA for b in acceptB)
  return bool(self.reach(self.idx(s,t))&m)
def collide(A,B,q,cut,R,Rnext):
 if not cut:
  return R.hits(A.start,B.start,A.accept,B.accept)
 # A prefix P moves A.start→p and transformed B r→accept.
 # A suffix S moves A p→accept and transformed B.start→r.
 for p in A.states:
  Z=R.reach(R.idx(p,B.start))
  for r in B.states:
   acceptA_mask=sum(1<<R.idx(a,r)for a in A.accept)
   if not Z&acceptA_mask:continue
   if Rnext.hits(A.start,r,[p],B.accept):return True
 return False
def benchmark(k,beta):
 A=[DFA(k,beta,z)for z in ('X','Y','W00','W01','W10','W11','V','V1','U')]
 cases=[(a,b,q,cut)for a,b in product(A,repeat=2)for q in range(k)for cut in(False,True)if cut or q or a!=b]
 t=monotonic();old=[bool(a.collision(b,q,cut))for a,b,q,cut in cases];told=monotonic()-t
 for a in A:a.reach.cache_clear()
 t=monotonic();out=[]
 for a,b in product(A,repeat=2):
  rel=[Relation(a,b,q)for q in range(k)]
  for q in range(k):
   for cut in(False,True):
    if not cut and not q and a==b:continue
    out.append(collide(a,b,q,cut,rel[q],rel[(q+1)%k]))
 tnew=monotonic()-t;assert old==out
 print(k,beta,len(cases),'collisions',sum(out),'old',round(told,4),'compact',round(tnew,4),'speedup',round(told/tnew,2),flush=True)
if __name__=='__main__':
 for k,b in ((6,1),(7,1),(7,2),(8,2)):benchmark(k,b)
