"""Exact twisted-phase collision test for bounded-marker regular families
with unordered presence obligations. The original support-mask DFA has
O(2^K) states. Remove its masks: each stage has unrestricted self loops
or a fixed marker transition. A synchronized product is a DAG apart
from self loops. On any stage path, every allowed self-loop can be
taken, in any order, so collect all of their fulfilled obligations
at once. Enumerate only marker interleavings (bounded by marker count),
not support subsets or word lengths. 
"""
from functools import lru_cache
from itertools import product
class Language:
 def __init__(self,k,beta,kind):
  self.k=k;self.kind=kind;self.beta=beta;a=k-5;A=a+2;C=a+3;D=a+4
  self.other=set(range(1,a+1))-{beta};self.bits={x:1<<i for i,x in enumerate(sorted(self.other))};self.beta_bit=1<<len(self.bits);self.full=(self.beta_bit<<1)-1
  if kind=='X':p=(a,0);x=y=beta;e=None
  elif kind=='Y':p=(A,0);x=y=beta;e=None
  elif kind[0]=='W':p=(a+1,0);x=C if kind[1]=='1'else beta;y=0 if kind[2]=='1'else beta;e=None
  elif kind in ('V','V1','U'):p=(A if kind=='V'else a+1,);x=C;y=0;e=D if kind=='U'else A
  else:raise ValueError(kind)
  self.move=[]
  for h in p:self.move.append({h:(len(self.move)+1,0)})
  for h in (x,y):
   i=len(self.move);self.move.append({**{v:(i,self.bits[v])for v in self.other},h:(i+1,0)})
  i=len(self.move);self.move.append({v:(i,self.bits.get(v,self.beta_bit))for v in self.other|{beta}})
  if e is not None:
   self.move[-1][e]=(i+1,0);self.move.append({})
  self.start=0;self.accept=len(self.move)-1
class Product:
 def __init__(self,A,B,q):
  self.A=A;self.B=B;self.q=q;self.full=A.full|(B.full<<A.beta_bit.bit_length());self.shift=A.beta_bit.bit_length()
  self.loops={};self.edges={}
  for i,j in product(range(len(A.move)),range(len(B.move))):
   loops=0;nonempty=False;edges=[]
   for a,(u,x)in A.move[i].items():
    if (z:=B.move[j].get((a+q)%A.k))is None:continue
    v,y=z;bits=x|(y<<self.shift)
    if u==i and v==j:loops|=bits;nonempty=True
    else:edges.append((u,v,bits))
   self.loops[i,j]=(loops,nonempty);self.edges[i,j]=edges
 @lru_cache(None)
 def paths(self,i,j):
  # all reachable endpoints with maximal collectible obligations, and
  # a flag that at least one character occurs. Traverse DAG exactly.
  L,loop=self.loops[i,j];out={(i,j,L,loop)}
  for u,v,B in self.edges[i,j]:
   for p,r,M,_ in self.paths(u,v):out.add((p,r,L|B|M,True))
  return frozenset(out)
def collide(A,B,q,cut,P,Q):
 if not cut:return any(p==A.accept and r==B.accept and M==P.full and ne for p,r,M,ne in P.paths(0,0))
 pref={}
 for r in range(len(B.move)):
  for p,t,M,ne in Q.paths(0,r):
   if ne and t==B.accept:pref.setdefault((p,r),set()).add(M)
 for p in range(len(A.move)):
  for s,r,M,ne in P.paths(p,0):
   if ne and s==A.accept:
    if any((N|M)==P.full for N in pref.get((p,r),())):return True
 return False
def run(k,beta,compare=False):
 from time import monotonic
 names=('X','Y','W00','W01','W10','W11','V','V1','U')
 A=[Language(k,beta,z)for z in names]
 if compare:
  from agent_square_orbit_automata import DFA
  D=[DFA(k,beta,z)for z in names]
 bad=[];t=monotonic();cases=0
 for i,j in product(range(len(A)),repeat=2):
  a,b=A[i],A[j];prod=[Product(a,b,q)for q in range(k)]
  for q in range(k):
   for cut in(False,True):
    if not cut and q==0 and i==j:continue
    x=collide(a,b,q,cut,prod[q],prod[(q+1)%k]);cases+=1
    if compare:assert x==bool(D[i].collision(D[j],q,cut)),(k,beta,i,j,q,cut,x)
    if x:bad.append((names[i],names[j],q,cut))
 print(k,beta,cases,'bad',len(bad),bad[:3],'seconds',round(monotonic()-t,4),flush=True)
 return bad
if __name__=='__main__':
 for k,b in ((6,1),(7,1),(7,2),(8,2)):run(k,b,True)
 for k in (10,12,14,16,20,30,42,64):run(k,k//2-2)
