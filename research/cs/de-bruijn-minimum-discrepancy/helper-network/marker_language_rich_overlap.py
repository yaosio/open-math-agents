"""Multiplicity lower bounds in bounded-marker overlap tests. Loops can
be repeated freely so any obligation they can satisfy is saturated;
nonloop edges contribute a finite count vector. A product stage path
therefore carries (unbounded-support mask, finite obligation list,
nonempty flag), polynomial in alphabet size for bounded marker count.
"""
from marker_language_overlap import Language
from itertools import product
from collections import Counter
from functools import lru_cache
class RichProduct:
 def __init__(self,A,B,q):
  self.shift=A.beta_bit.bit_length();self.full=A.full|(B.full<<self.shift)
  self.loop={};self.edge={}
  for i,j in product(range(len(A.move)),range(len(B.move))):
   loops=0;nonempty=False;edges=[]
   for a,(u,x)in A.move[i].items():
    z=B.move[j].get((a+q)%A.k)
    if z is None:continue
    v,y=z;bits=x|(y<<self.shift)
    if u==i and v==j:loops|=bits;nonempty=True
    else:edges.append((u,v,bits))
   self.loop[i,j]=(loops,nonempty);self.edge[i,j]=edges
 @lru_cache(None)
 def paths(self,i,j):
  L,ne=self.loop[i,j];out={(i,j,L,(),ne)}
  for u,v,bits in self.edge[i,j]:
   for p,r,M,C,_ in self.paths(u,v):
    F=L|M
    entries=tuple(sorted(x for x in C+tuple(i for i in range(self.full.bit_length())if bits>>i&1)if not F>>x&1))
    out.add((p,r,F,entries,True))
  return frozenset(out)
def sufficient(full,L,C,threshold=5):
 if L==full:return True
 counts=Counter(C);R=full&~L
 while R:
  bit=R&-R;R^=bit
  if counts[bit.bit_length()-1]<threshold:return False
 return True
def collide(A,B,q,cut,P,Q):
 if not cut:return any(p==A.accept and r==B.accept and ne and sufficient(P.full,L,C)for p,r,L,C,ne in P.paths(0,0))
 pre={}
 for r in range(len(B.move)):
  for p,t,L,C,ne in Q.paths(0,r):
   if ne and t==B.accept:pre.setdefault((p,r),set()).add((L,C))
 for p in range(len(A.move)):
  for s,r,L,C,ne in P.paths(p,0):
   if ne and s==A.accept:
    if any(sufficient(P.full,L|M,C+D)for M,D in pre.get((p,r),())):return True
 return False
def E_lang(k,beta):
 A=Language(k,beta,'V');A.kind='E';A.move[0]={k-2:(1,0)}
 return A
def test(k):
 beta=k//2-2;names=('X','Y','W00','W01','W10','W11','V')
 A=[Language(k,beta,z)for z in names]+[E_lang(k,beta)];bad=[]
 for i,j in product(range(len(A)),repeat=2):
  if i<6 and j<6:continue
  a,b=A[i],A[j];P=[RichProduct(a,b,q)for q in range(k)]
  for q in range(k):
   for cut in(False,True):
    if not cut and q==0 and i==j:continue
    if collide(a,b,q,cut,P[q],P[(q+1)%k]):bad.append((a.kind,b.kind,q,cut))
 print(k,'rich disjoint',len(bad),bad[:3],flush=True)
if __name__=='__main__':
 for k in (10,12,14,16,20,30,42,64):test(k)
