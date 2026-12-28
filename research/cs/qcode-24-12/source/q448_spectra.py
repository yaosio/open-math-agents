#!/usr/bin/env python3
"""Enumerate exact small quotient spectra for five normalized Q448 rare profiles."""
from q448_pattern_images import *
from itertools import product
W=[(x,y) for x in range(8) for y in range(8) if (x==1)^(y==1)]
cases=[(((0,0),(0,0)),[1,2]),(((0,2),(0,2)),[0,1]),(((2,2),(2,2)),[0,1]),(((0,2),(0,4),(0,7)),[0,0,0]),(((2,2),(2,4),(2,7)),[0,0,0])]
def spectra(T,zero=False,pat=0):
 r=[[0]*8 for _ in range(8)]
 for u in range(1,8):
  for v in range(1,8):
   a=20*(s[u]-1)*(s[v]-1)+2*sum((-1 if pat>>i&1 else 1)*(sg(u,x^1)-1)*(sg(v,y^1)-1) for i,(x,y) in enumerate(T))
   if a%16:return set()
   r[u][v]=a//16-3*zero
 goal=8*sum((-1 if pat>>i&1 else 1) for i,z in enumerate(T) if z==(1,1))-3*zero;rr=sum(map(sum,r));A=set()
 for z in ([1] if zero else range(3)):
  num=goal-rr+64*z
  if num%8:continue
  need=num//8
  for row in product(range(3),repeat=7):
   a=[z,*row];want=need-sum(s[u]*a[u] for u in range(8));opts=[]
   for v in range(1,8):
    choices=[b for b in range(3) if all(0<=s[u]*s[v]*(r[u][v]+s[u]*a[u]+s[v]*b-z)<=2 for u in range(1,8))]
    if not choices:break
    opts.append(choices)
   else:
    for col in product(*opts):
     b=[z,*col]
     if sum(s[v]*b[v] for v in range(8))!=want:continue
     n=[[s[u]*s[v]*(r[u][v]+s[u]*a[u]+s[v]*b[v]-z) for v in range(8)] for u in range(8)]
     assert n[0][0]==z and all(0<=q<=2 for row in n for q in row)
     vals=[]
     for x,y in W:
      w=sum(n[u][v]*sg(u,x)*sg(v,y) for u in range(8) for v in range(8))+3*zero
      assert w%4==0
      vals.append(w//4+8*zero)
     if zero and not all(0<=v<=32 for v in vals):continue
     A.add(tuple(vals))
 return A
if __name__=='__main__':
 for T,offsets in cases:
  P={sum(((-sg(h,z)+1)//2)<<i for i,z in enumerate(offsets)) for h in range(32)}
  A=spectra(T,True);B={p:spectra(T,False,p) for p in P}
  print('case',T,'h0',len(A),'other',{p:len(v) for p,v in B.items()},'a',list(A)[:3],flush=True)
