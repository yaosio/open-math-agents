#!/usr/bin/env python3
"""Exact enumerator test (feasible in relaxation) for odd Q=448 and one weight<=2 parity syndrome error."""
from math import comb
from fractions import Fraction as F
def K(j,i,n=24):return sum((-1)**h*3**(j-h)*comb(i,h)*comb(n-i,j-h) for h in range(max(0,j-(n-i)),min(j,i)+1))
W=[15,17,19,21]
# Invert 4x4 integer matrix exactly.
M=[[F(K(j,w)) for w in W]+[F(j==k) for k in range(4)] for j in range(4)]
for i in range(4):
 p=next(j for j in range(i,4) if M[j][i]);M[i],M[p]=M[p],M[i];v=M[i][i];M[i]=[x/v for x in M[i]]
 for j in range(4):
  if j!=i:
   v=M[j][i];M[j]=[x-v*y for x,y in zip(M[j],M[i])]
inv=[row[4:] for row in M]
examined=0;passes=[0]*5
for a in range(2):
 for b in range(2-a):
  T=a+b
  for c in range(173-2*T):
   for e1 in (0,1):
    e2=1-e1
    E={0:1,12:a,14:172-2*T-c,16:3*b+2*c+128*e1+623,18:276+2*T,20:976-a-4*b-2*c-128*e1,22:c,24:b}
    if min(E.values())<0:continue
    # Shadow counts 3/4 exact: H dual low errors = parity syndrome.
    C3=sum(E[w]*K(3,w) for w in E);C4=sum(E[w]*K(4,w) for w in E)
    if C3%2048 or C4%2048:continue
    if not (0<=C3//2048<=24 and 0<=C4//2048<=414):continue
    if e1 and C3:continue
    if e2 and C3//2048>22:continue
    # QO slack=16 after shadow1/2; A12/A24 each16, A13/A23 each8.
    for d in range(3-2*T):
     for e in range(3-2*T-d):
      examined+=1
      A={**E,13:d,23:e}
      B=[(4096 if j==0 else 0)-sum(v*K(j,w) for w,v in A.items()) for j in range(4)]
      x=[sum(a*b for a,b in zip(row,B)) for row in inv]
      if any(v.denominator!=1 or v<0 for v in x):continue
      passes[0]+=1;A.update({w:int(v) for w,v in zip(W,x)})
      if sum(v*K(4,w) for w,v in A.items()):continue
      passes[1]+=1
      Y=[sum(v*K(j,w) for w,v in A.items()) for j in range(25)]
      if any(y%4096 or y<4096*A.get(j,0) for j,y in enumerate(Y)):continue
      passes[2]+=1
      Z=[sum(v*(-1)**w*K(j,w) for w,v in A.items()) for j in range(25)]
      if any(z%4096 or z<0 for z in Z):continue
      passes[3]+=1
      if passes[3]==1: print('first relaxed survivor',A)
print('examined',examined,'stage survivors',passes)
# Later cubic geometry excludes this case; global enumerator alone does not.
