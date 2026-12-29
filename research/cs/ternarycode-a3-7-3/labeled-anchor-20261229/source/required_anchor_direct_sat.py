"""Exact 100-code branch with eight full anchor words fixed, arbitrary rest.
Use grouped cardinality of 92, all remaining pair incompatibilities,
and the necessary max-root distance-three degree>=16.
"""
from itertools import product,combinations
from pathlib import Path
import numpy as np,sys,json
from cnf_counter import CNF
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8);N=len(F)
A=json.load(open('/tmp/a373-required-labeled-anchors.json'))[int(sys.argv[1])]
assert A[0]==0 and all(np.count_nonzero(F[x]!=F[y])>=3 for x,y in combinations(A,2))
S=np.flatnonzero(np.min(np.count_nonzero(F[:,None,:]!=F[A][None,:,:],axis=-1),axis=1)>=3)
C=CNF(len(S));X={int(x):i+1 for i,x in enumerate(S)}
# 4 fixed coordinates -> at most 3 in a length-3 distance3 slice.
# Fix anchors reduce each block capacity exactly.
G=[]
for p in product(range(3),repeat=4):
 ids=[X[int(x)] for x in S[np.all(F[S,:4]==p,axis=1)]]
 c=3-int(np.count_nonzero(np.all(F[A,:4]==p,axis=1)))
 if not ids:continue
 C.atmost(ids,c);G.append([C.count(ids,k) for k in range(1,min(c,len(ids))+1)])
C.exact_groups(G,92)
for i,a in enumerate(S):
 ds=np.count_nonzero(F[S[:i]]!=F[a],axis=1)
 for b in S[:i][ds<3]:C.add(-X[int(a)],-X[int(b)])
rt=[X[int(x)] for x in S[np.count_nonzero(F[S],axis=1)==3]]
C.add(C.count(rt,9)) # seven fixed D3 neighbors already
name=f'/tmp/a373-required-anchor-{sys.argv[1]}'
C.dump(name+'.cnf')
Path(name+'.words').write_text(' '.join(map(str,S)))
print('anchor',sys.argv[1],'candidates',len(S),'variables',C.n,'clauses',len(C.C),flush=True)
