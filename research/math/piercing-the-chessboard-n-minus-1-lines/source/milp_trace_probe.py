"""Exploratory finite cover tests with exact integer incidence matrix.
A floating-point MILP infeasibility status is not an independently checked
proof certificate. Exact verify any primal candidate."""
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix
from maximal_traces import maximal
import sys
n=int(sys.argv[1]); seconds=float(sys.argv[2]) if len(sys.argv)>2 else 60
k,ms=maximal(n); indices=[];indptr=[0]
for m in ms:
 while m:
    b=m&-m;m-=b;indices.append(b.bit_length()-1)
 indptr.append(len(indices))
A=csc_matrix((np.ones(len(indices)),indices,indptr),shape=(n*n,len(ms)))
print(n,k,len(ms),A.nnz,flush=True)
res=milp(np.ones(len(ms)),integrality=np.ones(len(ms)),bounds=Bounds(0,1),
         constraints=LinearConstraint(A,1,np.inf),options={'time_limit':seconds,'mip_rel_gap':0})
print(res.message, 'fun',res.fun,'dual',getattr(res,'mip_dual_bound',None),'nodes',getattr(res,'mip_node_count',None),flush=True)
if res.x is not None:
 sel=[m for i,m in enumerate(ms) if res.x[i]>.5]
 cover=0
 for m in sel:cover|=m
 assert cover==(1<<(n*n))-1
 print('exact verified incumbent size',len(sel),flush=True)
