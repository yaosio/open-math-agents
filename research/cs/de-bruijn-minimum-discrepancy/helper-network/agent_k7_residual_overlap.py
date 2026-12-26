"""Exact regular-language audit of K7 binary sole-zero residual exit charts."""
from agent_double_pair_after_overlap import Lang,RichProduct,collide
from itertools import product
from time import monotonic
class RunLang:
 def __init__(self,kind,markers,loop_positions,min2,color):
  self.kind=kind;self.k=7;self.beta_bit=1;self.full=1;self.threshold=[min2];self.color=color;self.move=[]
  for i,x in enumerate(markers):
   T={x:(i+1,0)}
   if i in loop_positions:assert x!=2;T[2]=(i,1)
   self.move.append(T)
  self.move.append({2:(len(markers),1)}if len(markers)in loop_positions else {})
  self.start=0;self.accept=len(markers)
def run():
 A=[Lang(7,'V'),Lang(7,'U')]
 A[0].color='star2';A[1].color='uniform'
 # T1=2: 2^L 1 2^M 1 2^R
 A.extend([
 RunLang('V2ones',(3,5,0,1),{2,3,4},2,'star2'),
 RunLang('U2ones_M',(3,5,0,5,1),{2,4,5},1,'uniform'),
 RunLang('U2ones_R',(3,5,0,1,5),{2,5},1,'uniform'),
 RunLang('U2ones_L',(3,5,5,0,1),{3},1,'uniform'),
 # Sole1 at start.
 RunLang('Vone_start',(3,5,0),{3},3,'star2'),
 RunLang('Uone_start',(3,5,0,5),{3},2,'uniform'),
 # Sole1 nonstart, edit first2 before0.
 RunLang('Vone_later',(3,1,5,0),{3,4},2,'star3'),
 RunLang('Uone_later_R',(3,1,5,0,6),{3,4},1,'uniform'),
 RunLang('Uone_later_L',(3,1,5,6,0),{3},1,'uniform'),
 ])
 bad=[]
 for a,b in product(A,repeat=2):
  if a.color==b.color:continue
  P=[RichProduct(a,b,q)for q in range(7)]
  for p in P:p.threshold=a.threshold+b.threshold
  for q in range(7):
   for cut in (False,True):
    if collide(a,b,q,cut,P[q],P[(q+1)%7]):bad.append((a.kind,b.kind,q,cut))
 print('K7 residual cross-color conflicts',len(bad),bad,flush=True)
if __name__=='__main__':run()
