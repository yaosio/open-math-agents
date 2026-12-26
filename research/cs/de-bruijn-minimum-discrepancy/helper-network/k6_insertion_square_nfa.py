"""Exact bounded-stage NFA overlap check including the final uniform exit,
whose last zero can also be an ordinary binary loop symbol. Both loop
and forward marker transitions are allowed on that symbol; product
stage paths enumerate the two possibilities. No support obligations.
"""
from marker_language_overlap import collide
from itertools import product
from functools import lru_cache
class Lang:
 def __init__(self,name,stages):
  self.kind=name;self.k=6;self.full=0;self.beta_bit=1;self.start=0;self.move=[]
  for loops,mark in stages:
   i=len(self.move);D={a:[i]for a in loops}
   if mark is not None:D.setdefault(mark,[]).append(i+1)
   self.move.append(D)
  self.accept=len(self.move)-1
class P:
 def __init__(self,A,B,q):
  self.full=0;self.loops={};self.edges={}
  for i,j in product(range(len(A.move)),range(len(B.move))):
   L=False;E=set()
   for a,U in A.move[i].items():
    for u,v in product(U,B.move[j].get((a+q)%6,[])):
     if (u,v)==(i,j):L=True
     else:E.add((u,v))
   self.loops[i,j]=L;self.edges[i,j]=E
 @lru_cache(None)
 def paths(self,i,j):
  R={(i,j,0,self.loops[i,j])}
  for p,r in self.edges[i,j]:
   for u,v,_,_ in self.paths(p,r):R.add((u,v,0,True))
  return frozenset(R)
def fixed(*x):return [((),a)for a in x]
def T(prefix,edited=False,end=None):
 st=fixed(*prefix)+[((0,),4 if edited else 1),((0,),1)]
 return st+[((0,1),None)]if end is None else st+[((0,1),end),((),None)]
A=[Lang('O'+str(s),fixed(s)+[((1,),0),((0,1),None)])for s in (1,2,3)]
for name,p in [('X',(1,0,1)),('Y',(3,0,1)),('W00',(2,0,1)),('W01',(2,0,5)),('W10',(2,4,1)),('W11',(2,4,5)),('V',(3,5)),('V1',(3,5)),('V2',(2,5)),('U',(2,5))]:
 A.append(Lang(name,T(p,name in ('V1','V2','U'),0 if name=='U'else 3 if name.startswith('V')else None)))
bad=[];checks=0
for a,b in product(A,repeat=2):
 if a.kind.startswith('O')and b.kind.startswith('O'):continue
 if a.kind in ['X','Y','W00']and b.kind.startswith('O') or b.kind in ['X','Y','W00']and a.kind.startswith('O'):continue
 R=[P(a,b,q)for q in range(6)]
 for q in range(6):
  for cut in(False,True):
   if not cut and q==0 and a is b:continue
   checks+=1
   if collide(a,b,q,cut,R[q],R[(q+1)%6]):bad.append((a.kind,b.kind,q,cut))
print('All-length NFA overlap checks',checks,'bad',len(bad),bad[:40])
