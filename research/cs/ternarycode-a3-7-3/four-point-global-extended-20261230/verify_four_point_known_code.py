"""Check universal moment inequalities by exact rational orbit census of
an actual known code. This is an independent implementation diagnostic,
not a proof of general inequality validity.
"""
import sys,numpy as np
from fractions import Fraction
from math import lcm
from scipy.sparse import load_npz
size=int(sys.argv[1]);mom=sys.argv[2];prefix=sys.argv[3]
V=[]
for line in open(mom):
 i,k,n,a=map(int,line.split());assert i==len(V);V.append(Fraction(2187*n,size*a))
den=lcm(*(z.denominator for z in V));v=[int(z*den) for z in V];assert len(v)==2249
print('common denominator bits',den.bit_length(),'moments',V[:8])
def check(A,b):
 n=0;m=None
 for i in range(A.shape[0]):
  if b[i]!=0:continue
  t=sum(int(a)*v[j] for j,a in zip(A.indices[A.indptr[i]:A.indptr[i+1]],A.data[A.indptr[i]:A.indptr[i+1]]))
  assert t<=0,(i,t)
  n+=1;m=t if m is None else max(m,t)
 print('PASS',n,'max numerator',m)
check(load_npz(prefix+'-A.npz')[:33762],np.zeros(33762,int))
for suf in ('','2'):
 try:check(load_npz(prefix+'-extra-psd'+suf+'-A.npz'),np.load(prefix+'-extra-psd'+suf+'-b.npy'))
 except FileNotFoundError:pass
