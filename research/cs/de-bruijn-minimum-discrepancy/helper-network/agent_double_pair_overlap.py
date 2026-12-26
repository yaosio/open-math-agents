"""Exact marker-stage overlap for two-pair sparse families, no support-mask DFA."""
from marker_language_rich_overlap import RichProduct
from itertools import product
from collections import Counter
from time import monotonic
class Lang:
 def __init__(self,k,kind,ordered=True,rich=1):
  a=k-5;A=a+2;C=a+3;D=a+4;d=a-1;ordinary=set(range(1,a+1))
  self.k=k;self.kind=kind;self.bits={x:1<<(x-1)for x in ordinary};self.beta_bit=1<<(a-1);self.full=(1<<a)-1
  self.threshold=[rich]*a
  if kind in ('X','Y','W','P','Q'):
   self.threshold[0]=max(rich,2+(d==1));self.threshold[d-1]=max(self.threshold[d-1],2+(d==1))
  elif kind in ('R','V'):
   self.threshold[0]=max(rich,1+(d==1));self.threshold[d-1]=max(self.threshold[d-1],2 if d!=1 else 2)
  elif kind=='U':
   self.threshold[0]=max(rich,1);self.threshold[d-1]=max(rich,1)
  if kind=='X':p=(a,0);e=None
  elif kind=='Y':p=(A,0);e=None
  elif kind=='W':p=(a+1,0);e=None
  elif kind=='P':p=(D,);e=A
  elif kind=='Q':p=(1,);e=A
  elif kind=='R':p=(a+1,1);e=None
  elif kind in ('V','U'):p=(a+1,C);e=None
  else:raise ValueError(kind)
  self.move=[]
  for x in p:self.move.append({x:(len(self.move)+1,0)})
  # First1, then first d if d!=1 or second1 if d=1. If ordered False,
  # caller should use both orders separately (currently not used).
  old=(1,d);new=(0 if kind in ('R','V','U')else 1,A if kind=='U'else d)
  for j,(x,y)in enumerate(zip(old,new)):
   i=len(self.move);allowed=ordinary-{1,d}if j==0 else ordinary-{d}
   self.move.append({**{v:(i,self.bits[v])for v in allowed},y:(i+1,self.bits.get(y,0))})
  i=len(self.move);self.move.append({v:(i,self.bits[v])for v in ordinary})
  if e is not None:self.move[-1][e]=(i+1,0);self.move.append({})
  self.start=0;self.accept=len(self.move)-1

def sufficient(P,L,C):
 if L==P.full:return True
 counts=Counter(C);R=P.full&~L
 while R:
  bit=R&-R;R^=bit;i=bit.bit_length()-1
  if counts[i]<P.threshold[i]:return False
 return True

def collide(A,B,q,cut,P,Q):
 if not cut:return any(p==A.accept and r==B.accept and ne and sufficient(P,L,C)for p,r,L,C,ne in P.paths(0,0))
 pre={}
 for r in range(len(B.move)):
  for p,t,L,C,ne in Q.paths(0,r):
   if ne and t==B.accept:pre.setdefault((p,r),set()).add((L,C))
 for p in range(len(A.move)):
  for s,r,L,C,ne in P.paths(p,0):
   if ne and s==A.accept:
    if any(sufficient(P,L|M,C+D)for M,D in pre.get((p,r),())):return True
 return False
def test(k,rich=1):
 A=[Lang(k,z,rich=rich)for z in('X','Y','W','P','Q','R','V','U')];bad=[];t=monotonic()
 for i,j in product(range(len(A)),repeat=2):
  a,b=A[i],A[j];P=[RichProduct(a,b,q)for q in range(k)]
  for p in P:p.threshold=a.threshold+b.threshold
  for q in range(k):
   for cut in(False,True):
    if not cut and q==0 and i==j:continue
    if collide(a,b,q,cut,P[q],P[(q+1)%k]):
     if i==j and a.kind in ('V','U'):continue # Same constant prescribed color, harmless.
     bad.append((a.kind,b.kind,q,cut))
 print(k,'rich',rich,'bad',len(bad),bad[:10],'sec',monotonic()-t,flush=True)
 return bad
if __name__=='__main__':
 for k in(7,9,11,13,15,21,31):
  bad=test(k)
  if bad:test(k,rich=5)
