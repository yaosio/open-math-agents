"""Exact insertion-square stage overlaps against the direct marker chart.
Stage product reconstructs one shortest witness per shift/cut.
"""
from k6_insertion_square_nfa import *
class W:
 def __init__(self,A,B,q):
  self.A=A;self.B=B;self.q=q
 @lru_cache(None)
 def paths(self,i,j):
  R={(i,j,False):()}
  for a,U in self.A.move[i].items():
   for u,v in product(U,self.B.move[j].get((a+self.q)%6,[])):
    if (u,v)==(i,j):
     R[u,v,True]=(a,);continue
    for (s,t,ne),w in self.paths(u,v).items():
     key=s,t,True;word=(a,)+w
     if key not in R or len(word)<len(R[key]):R[key]=word
  return R
 def at(self,i,j,s,t):return self.paths(i,j).get((s,t,True))
def witness(a,b,q,cut):
 F=W(a,b,q);G=W(a,b,(q+1)%6)
 if not cut:
  w=F.at(0,0,a.accept,b.accept)
  return None if w is None else (w,0,tuple((x+q)%6 for x in w))
 out=[]
 for i,j in product(range(len(a.move)),range(len(b.move))):
  p=G.at(0,j,i,b.accept);s=F.at(i,0,a.accept,j)
  if p is not None and s is not None:
   w=p+s;v=tuple((x+q)%6 for x in s)+tuple((x+q+1)%6 for x in p)
   out.append((w,len(p),v))
 return min(out,key=lambda x:len(x[0])) if out else None
# Direct charts split required appearances into a finite union of marker orders.
D=[]
from itertools import permutations
for j,t in enumerate(sorted(set(permutations((0,0,1))))):D.append(Lang('D3A'+str(j),fixed(2,4)+[((0,1),a)for a in t]+[((0,1),None)]))
D.append(Lang('D3B',fixed(2,1)+[((1,),4), ((),0),((1,),None)]))
# Gap4: start0 source with exactly two zeros, first removed.
# E2 forbidden => at least one intervening 1 before last0.
D.append(Lang('D4A',fixed(2,4,1)+[((1,),0),((1,),None)]))
# Gap4: start0 retained. Exactly one following zero. Need a 1 somewhere.
D.append(Lang('D4Bpre',fixed(2,0)+[((0,1),1),((0,1),4),((1,),0),((1,),None)]))
D.append(Lang('D4Bpost0',fixed(2,0)+[((0,1),4),((1,),0),((),1),((1,),None)]))
D.append(Lang('D4Bpost1',fixed(2,0)+[((0,1),4),((1,),1),((1,),0),((1,),None)]))
D.append(Lang('D4C',fixed(2,1,0)+[((0,),4),((),0),((),None)]))
for a in A:
 if a.kind.startswith('O'):continue
 for b in D:
  for q in range(6):
   for cut in (False,True):
    x=witness(a,b,q,cut)
    if x is not None:print(a.kind,b.kind,q,cut,x)
