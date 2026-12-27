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

p2=int(sys.argv[1])if len(sys.argv)>1 else 3;light=int(sys.argv[2])if len(sys.argv)>2 else 0;limit=int(sys.argv[3])if len(sys.argv)>3 else 10**8
start=time.time();nodes=0;prunes=0;possible=[];graphs=Path('a21-binary-code/experiments/t12-d16-graphs.g6').read_bytes().splitlines();closed=0
for gi,l in enumerate(graphs):
 A=parse(l);M=20*np.eye(19,dtype=np.int64)+np.ones((19,19),dtype=np.int64)-12*A
 # Pair at distance2 in d16 graph must be distance10, so no extra edge.
 A2=A@A;allowed=[(i,j)for i in range(19)for j in range(i+1,19)if not A[i,j] and not A2[i,j]]
 result=[];used=[];before=nodes
 def rec(heavy,lt,pos):
  global nodes,prunes
  nodes+=1
  if nodes>limit:raise TimeoutError()
  remain=heavy+lt
  if negative_certificate(M,remain+1):prunes+=1;return
  if heavy==0:
   # At this node any number of light additions up to lt is permitted.
   if not negative_certificate(M,1):result.append(tuple(used));return
   if not lt:return
  if not remain:return
  weight=8 if heavy else 4
  for j in range(pos,len(allowed)):
   if j in [x[0]for x in used]:continue
   a,b=allowed[j];M[a,b]-=weight;M[b,a]-=weight;used.append((j,weight))
   rec(heavy-1,lt,j+1 if heavy>1 else 0) if heavy else rec(0,lt-1,j+1)
   used.pop();M[a,b]+=weight;M[b,a]+=weight
   if result:return
 try:rec(p2,light,0)
 except TimeoutError:
  print('CAPPED at graph',gi,'nodes',nodes);break
 if result:possible.append((gi,result[0]));print('POSSIBLE relaxed',gi,result[0],flush=True)
 else:closed+=1
 if gi%3==2:print('graphs',gi+1,'closed',closed,'nodes',nodes,'prunes',prunes,'seconds',round(time.time()-start,2),flush=True)
else:print('DONE',len(graphs),'closed',closed,'possible',len(possible),'nodes',nodes,'prunes',prunes,'seconds',round(time.time()-start,2),flush=True)
