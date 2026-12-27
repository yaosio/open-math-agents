# Exact rank-update pruning for singleton Gram matrices. Floating eigensolvers
# only propose integer negative subspaces; every rejection is certified exactly.
import numpy as np,sys,time,itertools
from pathlib import Path

def parse(l):
 n=l[0]-63;bits=[(x-63)>>i&1 for x in l[1:] for i in range(5,-1,-1)];A=np.zeros((n,n),dtype=np.int64);k=0
 for j in range(1,n):
  for i in range(j):A[i,j]=A[j,i]=bits[k];k+=1
 return A

def det(a):
 # Bareiss fraction-free determinant, pivoting permitted.
 A=[[int(x)for x in r]for r in a];n=len(A);sg=1;p=1
 for j in range(n-1):
  if A[j][j]==0:
   i=next((i for i in range(j+1,n) if A[i][j]),None)
   if i is None:return 0
   A[j],A[i]=A[i],A[j];sg=-sg
  z=A[j][j]
  for i in range(j+1,n):
   for k in range(j+1,n):A[i][k]=(A[i][k]*z-A[i][j]*A[j][k])//p
   A[i][j]=0
  p=z
 return sg*A[-1][-1]

def negative_certificate(M,k):
 # If matrix has at least k negative eigs, return an exact witness using
 # a rounded integer basis and Sylvester's criterion on -UᵀMU.
 w,v=np.linalg.eigh(M.astype(float));
 if w[k-1]>=-1e-8:return False
 U=np.rint(v[:,:k]*1000000).astype(np.int64);B=-(U.T@M@U)
 return all(det(B[:j,:j])>0 for j in range(1,k+1))

graphs=Path('a21-binary-code/experiments/t12-d16-graphs-r1.g6').read_bytes().splitlines()
assert len(graphs)==2
for i,l in enumerate(graphs):
 A=parse(l);M=20*np.eye(17,dtype=np.int64)+np.ones((17,17),dtype=np.int64)-12*A
 assert negative_certificate(M,2);print('graph',i,'exact negative rank >=2; at most one light update, impossible')
