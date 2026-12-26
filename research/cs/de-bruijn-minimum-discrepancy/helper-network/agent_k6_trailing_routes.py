"""Exact regular-language twisted-cut overlap, including arbitrary
cyclic internal automata (+epsilon). No word-length search."""
from collections import defaultdict,deque
from itertools import product
class NFA:
 def __init__(self,name,tokens):
  self.name=name;self.T=[defaultdict(set)];self.E=[set()];i=0
  def state():
   self.T.append(defaultdict(set));self.E.append(set());return len(self.T)-1
  # token (word as tuple of letters or tuple of frozenset choices,min,max)
  for word,lo,hi in tokens:
   # For bounded range, create copies and exits; unbounded loop.
   for j in range(lo):
    for a in word:
     z=state()
     for x in (a if isinstance(a,tuple)else(a,)):self.T[i][x].add(z)
     i=z
   if hi is None:
    end=state();self.E[i].add(end)
    prev=i
    for j,a in enumerate(word):
     z=i if j==len(word)-1 else state()
     for x in(a if isinstance(a,tuple)else(a,)):self.T[prev][x].add(z)
     prev=z
    i=end
   else:
    end=state();self.E[i].add(end)
    for j in range(hi-lo):
     for a in word:
      z=state()
      for x in(a if isinstance(a,tuple)else(a,)):self.T[i][x].add(z)
      i=z
     self.E[i].add(end)
    i=end
  self.accept=i
  # Close epsilon transitions explicitly.
  C=[]
  for p in range(len(self.T)):
   R={p};Q=[p]
   for q in Q:
    for z in self.E[q]:
     if z not in R:R.add(z);Q.append(z)
   C.append(R)
  self.acc={p for p,z in enumerate(C)if i in z}
  self.move=[]
  for p in range(len(self.T)):
   D=defaultdict(set)
   for q in C[p]:
    for a,R in self.T[q].items():
     for z in R:D[a]|=C[z]
   self.move.append(D)
def fix(*x):return [(tuple(x),1,1)]
def star(*x):return [(tuple(x),0,None)]
def run(a,lo=0,hi=None):return [((a,),lo,hi)]
def binary():return star((0,1))
def coll(A,B,q,cut):
 # q product on suffix (A cut->end,B start->cut) and q+1 on prefix
 def bfs(start,shift):
  seen={start:None};Q=[start]
  for s in Q:
   i,j,ne=s
   for a,U in A.move[i].items():
    for u,v in product(U,B.move[j].get((a+shift)%6,())):
     t=(u,v,1)
     if t not in seen:seen[t]=(s,a);Q.append(t)
  return seen
 def recover(R,s):
  out=[]
  while R[s] is not None:s,a=R[s];out.append(a)
  return tuple(reversed(out))
 if not cut:
  R=bfs((0,0,0),q)
  for s in R:
   if s[0]in A.acc and s[1]in B.acc and s[2]:return recover(R,s)
  return None
 # Enumerate B cut states and find all corresponding A cut states
 pref={}
 for b in range(len(B.move)):
  R=bfs((0,b,0),(q+1)%6)
  for s in R:
   if s[1]in B.acc and s[2]:pref.setdefault((s[0],b),recover(R,s))
 for a in range(len(A.move)):
  R=bfs((a,0,0),q)
  for s in R:
   if s[0]in A.acc and s[2] and (a,s[1])in pref:
    p=pref[a,s[1]];return p+recover(R,s),len(p)
 return None

def old():
 T=lambda b:run(0)+fix(4 if b else 1)+run(0)+fix(1)+binary()
 A=[NFA('O'+str(s),fix(s)+run(1)+fix(0)+binary())for s in (1,2,3)]
 for name,p in [('W01',(2,0,5)),('W10',(2,4,1)),('W11',(2,4,5))]:
  A.append(NFA(name,fix(p[0])+run(1)+fix(p[1])+run(0)+fix(p[2])+T(False)))
 for name,h,b,e in [('V',3,False,3),('V1',3,True,3),('V2',2,True,3),('H',2,True,0)]:
  A.append(NFA(name,fix(h)+run(0)+fix(5)+T(b)+fix(e)+run(2)))
 A.append(NFA('direct1',fix(2)+binary()+fix(4)+binary()))
 A.append(NFA('direct2',fix(2)+binary()+fix(4)+binary()+fix(4)+binary()))
 A.append(NFA('Pchart',fix(4,0,3,2,1,5)+star((1,2))))
 P=[4,0,3,2,1,5];W=P+[1]*6;H={tuple(W)}
 for t in range(5):
  for j in reversed(range(t,t+6)):
   if W[j]==1:continue
   A1=W[:];A1[j+1]=A1[j];H.add(tuple(A1));W[j+1],W[j]=W[j],W[j+1];H.add(tuple(W))
 for i,w in enumerate(sorted(H)):A.append(NFA('backbone'+str(i),fix(*w)+run(2,13)))
 return A

def new():
 P=fix(2)+run(0)+fix(5)+run(0)+fix(4)+run(0)+fix(1)+binary()+fix(0)
 G=fix(*([0,1]*5));R=star(0,1)+run(0,0,1)+fix(4)
 Q=fix(2)+run(0)+fix(0)+run(0)+fix(4)+run(0)+fix(1)+binary()+fix(0)+run(3,2,17)
 P3=P+run(3,2,17)
 Q0=fix(2)+run(0)+fix(0)+run(0)+fix(0)+run(0)+fix(1)+binary()+fix(0)+run(3,2,17)
 return [NFA('move5_dup',P3+G+fix(5,1,0,1)+R),
         NFA('move5_done',Q+G+fix(5,1,0,1)+R),
         NFA('move4_dup',Q+G+fix(5,1,4,1)+R),
         NFA('move4_done',Q0+G+fix(5,1,4,1)+R),
         NFA('tag',P+run(3,0,17)+run(2,24)+fix(4)),
         NFA('convert_even',P+run(3,2,17)+fix(0,1)+star(0,1)+run(2)+fix(4)),
         NFA('convert_odd',P+run(3,2,17)+star(0,1)+fix(0)+run(2)+fix(4))]
if __name__=='__main__':
 A=old();B=new();K=[]
 for a,b in [(a,b)for a in B for b in A+B]:
  for q in range(6):
   for cut in (False,True):
    if a is b and not cut and not q:continue
    R=coll(a,b,q,cut)
    if R is not None:print(a.name,b.name,q,cut,R,flush=True);K.append((a.name,b.name,q,cut))
 print('TOTAL',len(K),K,flush=True)
