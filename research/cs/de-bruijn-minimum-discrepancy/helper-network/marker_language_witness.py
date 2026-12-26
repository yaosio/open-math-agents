"""Concrete counterexample reconstruction in the bounded-stage overlap test.
No support-mask DFA. Collect every useful product self-loop at a stage,
and only enumerate marker interleavings. A stored word attains its
recorded obligation mask; exact language membership is checked afterward.
"""
from marker_language_overlap import Language
from functools import lru_cache
from itertools import product
def accepts(A,w):
 i=0;bits=0
 for a in w:
  if a not in A.move[i]:return False
  i,b=A.move[i][a];bits|=b
 return i==A.accept and bits==A.full
class P:
 def __init__(self,A,B,q):
  self.full=A.full|(B.full<<A.beta_bit.bit_length());self.loop={};self.edge={}
  for i,j in product(range(len(A.move)),range(len(B.move))):
   L=0;W=[];fallback=None;E=[]
   for a,(u,x)in A.move[i].items():
    v=B.move[j].get((a+q)%A.k)
    if v is None:continue
    v,y=v;bits=x|(y<<A.beta_bit.bit_length())
    if u==i and v==j:
     fallback=a
     if bits&~L:W.append(a);L|=bits
    else:E.append((a,u,v,bits))
   if not W and fallback is not None:W=[fallback]
   self.loop[i,j]=(L,tuple(W));self.edge[i,j]=E
 @lru_cache(None)
 def paths(self,i,j):
  L,W=self.loop[i,j];R={(i,j,L,bool(W)):W}
  for a,u,v,D in self.edge[i,j]:
   for (s,t,M,_),T in self.paths(u,v).items():
    key=s,t,L|D|M,True;w=W+(a,)+T
    if key not in R or len(w)<len(R[key]):R[key]=w
  return R
def witness(A,B,q,cut=True):
 F=P(A,B,q)
 if not cut:
  return next((w for(p,r,M,ne),w in F.paths(0,0).items()if p==A.accept and r==B.accept and M==F.full and ne),None)
 G=P(A,B,(q+1)%A.k);pre={}
 for r in range(len(B.move)):
  for(p,t,M,ne),w in G.paths(0,r).items():
   if t==B.accept and ne:pre.setdefault((p,r),[]).append((M,w))
 for p in range(len(A.move)):
  for(s,r,M,ne),w in F.paths(p,0).items():
   if s==A.accept and ne:
    for N,v in pre.get((p,r),[]):
     if M|N==F.full:
      x=v+w;y=tuple((a+q)%A.k for a in w)+tuple((a+q+1)%A.k for a in v)
      assert accepts(A,x)and accepts(B,y)
      return x,len(v),y
 return None
if __name__=='__main__':
 for k in (10,12,14,16,20,64):
  beta=k//2-2;A=Language(k,beta,'W11');B=Language(k,beta,'V1')
  r=witness(A,B,1)
  assert r is not None
  print(k,'length',len(r[0]),'cut',r[1],'first',r[0][:7],'last',r[0][-6:])
