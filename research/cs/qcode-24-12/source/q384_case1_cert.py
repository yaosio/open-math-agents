#!/usr/bin/env python3
"""Replay exact Parseval/cubic-moment obstruction for first surviving Q384 profile."""
from q384_parseval import values,Q
T=(0,1,2,7,11,15);x=-1
A=values(T,x,0,True);P=[0,33]
assert A=={(22,22,22,18,22,22)}
a=next(iter(A))
# For nonzero h on D, possible Fourier spectra depend only on h(t_radical).
# h=0 spectrum a; pattern33 occurs32 times, pattern0 31 times.
def tw(v,p,zero):
 g=[4*c-64*zero for c in v]
 return sum((-1 if p>>i&1 else 1)*sum(g[j]*g[Q.index(y^t)] for j,y in enumerate(Q) if (y^t) in Q) for i,t in enumerate(T))
co=[-16,-16,-16,16,-16,-16]
for p in P:
 B=values(T,x,p,False)
 for v in B:
  if not all(abs(t)<=u and (t-u)%2==0 for t,u in zip(v,a)):continue
  assert (3072 if p==33 else 0)+sum(c*z*z for c,z in zip(co,v))+tw(v,p,False)>=0
# Sum of squares by Parseval, and cubic moment sum over low spectrum.
# TTT=0, TTW=0 because all rare T lie in linear half, TWW exact.
rhs=3072*32+sum(c*(64*u-u*u) for c,u in zip(co,a))+(-21504)*64//24-tw(a,0,True)
assert rhs==-24576
print('Q384 first profile impossible: nonnegative weighted spectrum sum equals',rhs)
