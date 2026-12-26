"""Disjointness audit for alternative exit when all d precede first1.
V -> H: d->a+1 (+2), H -> J: head(a+1)->A (+1), uniform.
"""
from agent_double_pair_after_overlap import Lang,RichProduct,collide
from itertools import product
from time import monotonic
class Reverse:
 def __init__(self,k,kind):
  a=k-5;A=a+2;C=a+3;D=a+4;d=a-1;ordinary=set(range(1,a+1));assert d!=1
  self.k=k;self.kind='R'+kind;self.bits={x:1<<(x-1)for x in ordinary};self.beta_bit=1<<(a-1);self.full=(1<<a)-1
  self.threshold=[1]*a
  if kind in ('X','Y','W','P','Q'):self.threshold[0]=2;self.threshold[d-1]=2
  elif kind in ('R','V'):self.threshold[0]=1;self.threshold[d-1]=2
  else:self.threshold[0]=1;self.threshold[d-1]=1
  if kind=='X':p=(a,0);e=None
  elif kind=='Y':p=(A,0);e=None
  elif kind=='W':p=(a+1,0);e=None
  elif kind=='P':p=(D,);e=A
  elif kind=='Q':p=(1,);e=A
  elif kind=='R':p=(a+1,1);e=None
  elif kind in ('V','H'):p=(a+1,C);e=None
  elif kind=='J':p=(A,C);e=None
  else:raise ValueError(kind)
  self.move=[]
  for x in p:self.move.append({x:(len(self.move)+1,0)})
  new=(a+1 if kind in ('H','J')else d,0 if kind in ('R','V','H','J')else 1)
  for j,y in enumerate(new):
   i=len(self.move);allowed=ordinary-{1,d}if j==0 else ordinary-{1}
   self.move.append({**{v:(i,self.bits[v])for v in allowed},y:(i+1,self.bits.get(y,0))})
  i=len(self.move);self.move.append({v:(i,self.bits[v])for v in ordinary-{d}})
  if e is not None:self.move[-1][e]=(i+1,0);self.move.append({})
  self.start=0;self.accept=len(self.move)-1
def color(A):
 z=A.kind
 if z in ('V','RV'):return 'STAR_D'
 if z=='RH':return 'STAR_1'
 if z in ('U','RJ'):return 'UNIFORM'
 return None
def test(k):
 A=[Lang(k,z)for z in('X','Y','W','P','Q','R','V','U')]+[Reverse(k,z)for z in('X','Y','W','P','Q','R','V','H','J')]
 bad=[];t=monotonic()
 for i,j in product(range(len(A)),repeat=2):
  a,b=A[i],A[j]
  if not a.kind.startswith('R') and not b.kind.startswith('R'):continue
  ca,cb=color(a),color(b)
  if ca is not None and ca==cb:continue
  P=[RichProduct(a,b,q)for q in range(k)]
  for p in P:p.threshold=a.threshold+b.threshold
  for q in range(k):
   for cut in (False,True):
    if not cut and q==0 and i==j:continue
    if collide(a,b,q,cut,P[q],P[(q+1)%k]):bad.append((a.kind,b.kind,q,cut))
 print(k,'bad',len(bad),bad[:12],'sec',monotonic()-t,flush=True)
if __name__=='__main__':
 for k in(8,9,11,15,21):test(k)
