#!/usr/bin/env python3
"""Exact n=12 mu=3 low-weight residual: 8 exceptional coords and 2 ordinary pairs.
Group order divisible 7 forces an ordinary 7-cycle on exception (see note).
No generic graph enumeration. Moment filtering is exact int64.
"""
from itertools import product,permutations
import numpy as np
from collections import Counter

def shift(x):return ((x<<1)&127)|(x>>6)
def span(v):
 s={0}
 for x in v:s|={y^x for y in tuple(s)}
 return s
orbits=set()
for x in range(1,128):
 if x.bit_count()%2:continue
 v=[]
 for _ in range(7):v.append(x);x=shift(x)
 if len(span(v))==8:orbits.add(tuple(sorted(v)))
assert len(orbits)==2
U,V=sorted(orbits);assert not set(U)&set(V) and all(x.bit_count()==4 for x in U+V)
E={x:1 for x in U};E.update({x:-1 for x in V}); E.update({x^255:s for x,s in list(E.items())})
assert len(E)==28
assert all(sum(E.get(x^(1<<i),0) for i in range(8))==0 for x in range(256))
F={}
for s in range(4):
 x=(3 if s&1 else 0)|(12 if s&2 else 0)
 for y,v in E.items():F[x|(y<<4)]=(-1 if s.bit_count()%2 else 1)*v
assert len(F)==112
assert all(sum(F.get(x^(1<<i),0) for i in range(12))==0 for x in range(4096))
Z=np.array([[1-2*(x>>i&1) for i in range(12)] for x in F],dtype=np.int64)
rows=[]
for s in (-1,1):rows.append((np.full(8,s,dtype=np.int64),np.full(8,s,dtype=np.int64)))
for a,b in product((-1,1),repeat=2):
 x=np.array([a]*7+[b],dtype=np.int64);rows.append((x,-x))
C=Counter(); survivors=[]
for e in product((-1,1),repeat=4):
 Q0=np.zeros((12,12),dtype=np.int64)
 for i in range(7):
  for j in range(i+1,7):Q0[4+i,4+j]=Q0[4+j,4+i]=e[min(j-i,7-(j-i))-1]
 for i in range(7):Q0[4+i,11]=Q0[11,4+i]=e[3]
 for p0,p1 in product((-1,1),repeat=2):
  Q0[0,1]=Q0[1,0]=p0;Q0[2,3]=Q0[3,2]=p1
  for c in product((-1,1),repeat=4):
   if sum(c):continue
   Q0[:2,2:4]=np.array(c,dtype=np.int64).reshape(2,2);Q0[2:4,:2]=Q0[:2,2:4].T
   for a,b in product(rows,repeat=2):
    Q=Q0.copy();Q[:2,4:]=a;Q[2:4,4:]=b;Q[4:,:4]=Q[:4,4:].T
    C['candidates']+=1
    A=Q.copy()
    for k in range(1,12):
     v=np.sum((Z@A)*Z,axis=1)
     if np.any(v!=v[0]):break
     C[f'mom{k}']+=1
     A=A@Q
    else:survivors.append(Q)
print('Cyclic U,V:',U,V,'moment counts',sorted(C.items()),'survivors',len(survivors),flush=True)
# Exact witness for each survivor: all support-preserving permutations of
# exceptional block, ordinary pair preserving. Signs on exception uniform;
# from Seidel edges possible signs determined up to global negation.
# Precompute exceptional permutations preserving T up to global parity sign.
def pmask(x,p):return sum((x>>i&1)<<p[i] for i in range(len(p)))
ep=[p for p in permutations(range(8)) if all(pmask(x,p) in E for x in E)]
print('exception support perms',len(ep),flush=True)
ps=[]
for sw0,sw1,pswap in product((0,1),repeat=3):
 for p in ep:
  q=tuple(2*((i//2)^pswap)+(i%2^((sw0,sw1)[i//2])) for i in range(4))+tuple(4+x for x in p)
  ps.append(np.array(q,dtype=np.int64))
base=min(x for x in F if F[x]>0);unresolved=0
for Q in survivors:
 for p in ps:
  R=Q[np.ix_(p,p)]; s=Q[0]*R[0];s[0]=1
  if not np.array_equal(Q,R*s[:,None]*s[None,:]):continue
  y=sum(1<<p[i] for i in range(12) if ((base>>i&1)^(s[i]<0)))
  if y in F and F[y]<0:break
 else:unresolved+=1
print('exact opposite-sign automorphisms',len(survivors)-unresolved,'unresolved',unresolved)
assert unresolved==0

# Same order-seven residual at n=8 (no ordinary pairs). Moment support
# is just the exceptional sign trade E; rank7 comes from each Hadamard side.
Z8=np.array([[1-2*(x>>i&1) for i in range(8)] for x in E],dtype=np.int64)
C8=Counter(); surv8=[]
for e in product((-1,1),repeat=4):
 Q=np.zeros((8,8),dtype=np.int64)
 for i in range(7):
  for j in range(i+1,7):Q[i,j]=Q[j,i]=e[min(j-i,7-(j-i))-1]
 for i in range(7):Q[i,7]=Q[7,i]=e[3]
 C8['candidates']+=1; A=Q.copy()
 for k in range(1,8):
  v=np.sum((Z8@A)*Z8,axis=1)
  if np.any(v!=v[0]):break
  C8[f'mom{k}']+=1; A=A@Q
 else:surv8.append(Q)
u8=0;x8=min(x for x in E if E[x]>0)
for Q in surv8:
 for p in ep:
  p=np.array(p,dtype=np.int64);R=Q[np.ix_(p,p)];s=Q[0]*R[0];s[0]=1
  if not np.array_equal(Q,R*s[:,None]*s[None,:]):continue
  y=sum(1<<p[i] for i in range(8) if ((x8>>i&1)^(s[i]<0)))
  if y in E and E[y]<0:break
 else:u8+=1
print('n8 counts',sorted(C8.items()),'survivors',len(surv8),'opposite',len(surv8)-u8,'unresolved',u8)
assert u8==0
