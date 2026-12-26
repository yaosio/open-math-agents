"""Exact absence of normalized private repairs in an affine
family, for nonstar buffers and uniform free bridges."""
from symbolic_pump_multi import *
def any_private(S):
 d=len(S[0][2])
 for flags in product((0,1),repeat=d):
  idx=[i for i,f in enumerate(flags)if f];Z=(0,)*len(idx)
  V=[(x,l+dot(P,flags),tuple(P[i]for i in idx))for x,l,P in S]
  N=sum(l for a,l,P in V);NN=sumcol((P for a,l,P in V),Z)
  for i,(x,l,P)in enumerate(V):
   T=list(V[i+1:])+[((y+1)%5,c,Q)for y,c,Q in V[:i]]+[((x+1)%5,l-1,P)]
   T=[(y,c,Q)for y,c,Q in T if c]
   if any(y==x for y,c,Q in T):continue
   for q in range(5):
    h=(x+q)%5
    for I in(-1,0):
     L={a%5:a for a in range(I,I+4)}
     if any((y+q)%5 not in L for y,c,Q in T):continue
     R=[(L[(y+q)%5],c,Q)for y,c,Q in T]
     A0=N-sum(y*c for y,c,Q in R);C=add(NN,mul(sumcol((mul(Q,y)for y,c,Q in R),Z),-1))
     for A in range(I,I+4):
      if A%5==h:continue
      W=(A,)+tuple(y for y,c,Q in R)
      if I in W and I+3 in W and W.index(I+3)<len(W)-1-W[::-1].index(I):continue
      if free(tuple(y%5 for y in W)):continue
      if nonneg_equation(C,A-A0):return True
 return False
