#!/usr/bin/env python3
"""Algebraic residue pruning: k(h) counts C_y points with h·z=1.
The bit j of k(h) is a Boolean polynomial degree <=2^j; enforce low bits on spectrum tuples.
"""
from q384_parseval import *
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
import sys,time
idx=int(sys.argv[1]);T,x,P=cases[idx];a=next(iter(values(T,x,0,True)))
off=[0,1,0,2,0,3] if idx==1 else [0,1,0,0,0,1]
V=IDPool();F=CNF();false=V.id();F.append([-false])
def xor(A):
 z=false
 for a in A:
  if z==false:z=a;continue
  o=V.id()
  F.extend([[a,z,-o],[-a,-z,-o],[a,-z,o],[-a,z,o]])
  z=o
 return z
jmax=int(sys.argv[2]);vals={}
for j in range(6):
 for bit in range(1,jmax+1): # bit0 fixed zero by all C_hat mod4
  mons=[u for u in range(1,64) if u.bit_count()<=2**bit]
  v={m:V.id() for m in mons}
  for h in range(64):vals[j,bit,h]=xor(v[m] for m in mons if m&h==m)
for h in range(1,64):
 pat=sum(((-sg(h,z)+1)//2)<<i for i,z in enumerate(off))
 B=[v for v in values(T,x,pat,False) if all(abs(t)<=u and (t-u)%4==0 for t,u in zip(v,a))]
 patterns={tuple(((a[j]-t)//2)>>bit&1 for j,t in enumerate(v) for bit in range(1,jmax+1)) for v in B}
 if not patterns:print("empty at",h,pat,"lenB",len(B));F.append([]);continue

 # forbid every pattern not allowed via clauses, if many bits use one-hot instead.
 bits=[vals[j,bit,h] for j in range(6) for bit in range(1,jmax+1)]
 if len(bits)<=8:
  from itertools import product
  for p in product((0,1),repeat=len(bits)):
   if p not in patterns:F.append([b if not x else -b for b,x in zip(bits,p)])
 else:
  u=[V.id() for p in patterns];F.extend(CardEnc.equals(u,1,vpool=V,encoding=EncType.seqcounter).clauses)
  for sel,p in zip(u,patterns):
   for b,xx in zip(bits,p):F.append([-sel,b if xx else -b])
print('idx',idx,'bits',jmax,'vars',V.top,'clauses',len(F.clauses),flush=True)
S=Solver(name='cadical195',bootstrap_with=F);S.conf_budget(300000)
st=time.monotonic();r=S.solve_limited();print('status',r,'seconds',time.monotonic()-st,S.accum_stats(),flush=True)
if r is False:F.to_file('/tmp/q384-residue-'+str(idx)+'-'+str(jmax)+'.cnf')
S.delete()
