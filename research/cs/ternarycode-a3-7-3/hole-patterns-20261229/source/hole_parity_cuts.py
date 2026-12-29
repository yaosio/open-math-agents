"""Redundant exact parity constraints in ternary radius-one packing.
In F_2, the Hamming adjacency A is a sum of commuting idempotents
(each coordinate K_3 adjacency J+I, since J^2=J mod2). Thus A^2=A.
For code centers x and uncovered vertices h, h=1+(I+A)x mod2
because radius-one balls are disjoint, hence A h=0. Every vertex has
an even number of uncovered neighbors. The rank of A is 1094 in dimension 7;
select original sparse independent parity checks by GF(2) elimination.
This gives an alternative global representation, not a proof of A3(7,3).
"""
from itertools import product
from binary_count import xor2,binsum,exact
F=list(product(range(3),repeat=7));ix={w:i for i,w in enumerate(F)}
def neighbor(w):
 return [ix[w[:i]+(v,)+w[i+1:]] for i in range(7) for v in range(3) if v!=w[i]]
N=[neighbor(w) for w in F]
def independent_rows():
 basis={};chosen=[]
 for i,a in enumerate(N):
  r=sum(1<<j for j in a)
  while r:
   j=r.bit_length()-1
   if j not in basis:basis[j]=r;chosen.append(i);break
   r^=basis[j]
 assert len(chosen)==1094
 return chosen
def apply_holes(C,X,cardinality=None):
 H=[C.var() for w in F]
 for i,w in enumerate(F):
  q=[X[F[j]] for j in [i]+N[i] if F[j] in X]
  C.add(H[i],*q)
  for v in q:C.add(-H[i],-v)
 for i in independent_rows():
  q=[H[j] for j in N[i]]
  # Balanced XOR tree, all 14 neighbors must have even parity.
  while len(q)>1:q=[xor2(C,q[k],q[k+1]) if k+1<len(q) else q[k] for k in range(0,len(q),2)]
  C.add(-q[0])
 if cardinality is not None:exact(C,binsum(C,H),cardinality)
 return H
if __name__=='__main__':
 import pathlib,time
 t=time.monotonic();R=independent_rows();print('rank',len(R),'dimension',2187-len(R))
 for seed in (1,2,3):
  A={ix[tuple(map(int,w))] for w in pathlib.Path(f'/tmp/a373-fiber-seed-orbseed-{seed}.txt').read_text().split()};assert len(A)==99
  H=set(range(2187))-{i for a in A for i in [a]+N[a]};assert len(H)==702
  assert all(sum(j in H for j in q)%2==0 for q in N)
  print('seed',seed,'holes',len(H),'all parity equations pass')
 print('secs',time.monotonic()-t)
