"""Exact all-length unique-one exit-star separation from H global tag route overapproximations."""
from agent_k6_binary_tail_move import *
A=[NFA('R1',fix(1)+run(0,3)+fix(3,1,5)),NFA('R2',fix(1)+run(0,1)+fix(3,0,3,1,5)),NFA('R1small',fix(1,0,0,3,1,5)),NFA('R2small',fix(1,0,2,3,1,5))]
B=new()+prefix()+inside0()+inside1()+tail()+move()
B += [b for b in old() if b.name.startswith('Pchart') or b.name.startswith('backbone')]
bad=[];n=0
for a,b in product(A,B):
 for q in range(6):
  for cut in(False,True):
   n+=1
   R=coll(a,b,q,cut)
   if R is not None:bad.append((a.name,b.name,q,cut,R))
print('unique-one R1/R2 versus H global tag/P/backbone',n,'bad',len(bad),bad[:30])
