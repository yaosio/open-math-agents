from itertools import combinations,product
import numpy as np,sys
from cnf_counter import CNF
w=int(sys.argv[1]);k=int(sys.argv[2])
W=np.array([x for x in product(range(3),repeat=7) if x>tuple((-v)%3 for v in x) and sum(v!=0 for v in x)==w],dtype=np.int8)
# normalize any one selected orbit to first candidate, deleting incompatible ones
a=np.flatnonzero(np.all(W==[2]*w+[0]*(7-w),axis=1))[0]
D=np.count_nonzero(W[:,None]!=W[None,:],axis=-1);E=np.count_nonzero(W[:,None]!=(-W[None,:])%3,axis=-1)
ok=(D>=3)&(E>=3)
ids=np.r_[a,np.flatnonzero(ok[a])];W=W[ids];ok=ok[np.ix_(ids,ids)]
S=np.sum((W!=0)*(1<<np.arange(7)),axis=1)
C=CNF(len(W));C.add(1)
for i in range(len(W)):
 for j in range(i):
  if not ok[i,j]:C.add(-i-1,-j-1)
groups=[];cap={3:1,4:1,5:1,6:2,7:8}[w]
for s in np.unique(S):
 xs=(np.flatnonzero(S==s)+1).tolist();C.atmost(xs,cap);groups.append([C.count(xs,j) for j in range(1,min(len(xs),cap)+1)])
C.exact_groups(groups,k)
fn=f'/tmp/a373-antipodal-w{w}-{k}.cnf';C.dump(fn);open(fn+'.words','w').write('\n'.join(''.join(map(str,v)) for v in W)+'\n')
print(w,k,'vars',C.n,'clauses',len(C.C),flush=True)
