import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import bellman_ford, NegativeCycleError
# Hng-Rathke Lemma 2.8 lower bounds, integer exact.
def phi(x,y):
 if x==y:return x
 if x+1<y and 3*y<=4*x:return 4*x-3*y+2
 if 3*y>4*x and 2*y<3*x:return 1
 if 3*y>2*x and y<x-1:return y
 return 0
def trial(a,b):
 xs=np.arange(a,b+1);m=len(xs);P=np.array([[phi(int(x),int(y)) for y in xs]for x in xs])
 W=np.maximum(P[:,:,None]+P[None,:,:],P[:,None,:])
 # Weight of every two-step window is <= sum of its two actual start gaps. 
 # Solve potentials in the graph of ordered period pairs; add a source with zero-weight edges.
 i,j,k=np.indices(W.shape);rows=(i*m+j).ravel();cols=(j*m+k).ravel();src=m*m; rr=np.r_[rows,np.full(src,src)];cc=np.r_[cols,np.arange(src)]
 vals=W.ravel();lo,hi=0,2*a*100
 while hi-lo>1:
  x=(lo+hi)//2
  # integer weights; scipy computes distances in double but <=2^53 and verify inequalities exactly.
  data=np.r_[100*vals-x,np.zeros(src,dtype=np.int64)]
  A=csr_matrix((data,(rr,cc)),shape=(src+1,src+1))
  try:
   d=bellman_ford(A,directed=True,indices=src)
   h=d[:src].astype(np.int64)
   assert np.min(100*vals-x+h[rows]-h[cols])>=0
   lo=x
  except NegativeCycleError:hi=x
 print(a,b,'certified min weighted cycle >=',lo/100,'actual average gap >=',lo/200,'density coefficient a/gap <=',200*a/lo if lo else None,flush=True)
for a in [8,12,20,32,50,80]:
 trial(a,(3*a-1)//2)
