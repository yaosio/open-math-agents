"""Explore deleting one member of a certified forbidden core, sharing SAT
learned clauses across all tests. Any code containing S\{x} uses only words
with at most one conflict with S (self equality included as conflict).
The pool includes S itself. Therefore exclusion of a deletion in this
restricted graph is an unconditional actual-word exclusion. A fresh direct
residual CNF + independent proof is required for final candidate.
"""
import itertools as I,numpy as np,sys,json
from pathlib import Path
from cnf_counter import CNF
sys.setrecursionlimit(10000)
W=np.array(list(I.product(range(3),repeat=7)),np.int8)
r=json.load(open(sys.argv[1]))[int(sys.argv[2])];S=r['words'];assert r['verified']
D=np.count_nonzero(W[:,None]!=W[S],axis=2);b=(D<3).sum(axis=1)
V=np.flatnonzero(b<=1).tolist();assert set(S)<=set(V)
X={w:i+1 for i,w in enumerate(V)};C=CNF(len(V));C.add(C.count(list(X.values()),100))
for u,v in I.combinations(V,2):
 if sum(W[u]!=W[v])<3:C.add(-X[u],-X[v])
# Known rank bound. For the actual candidate pool P(S).
P=[X[w] for w in V if b[w]==0];assert len(P)==r['pool']
C.atmost(P,99-len(S))
p=Path(sys.argv[3]);C.dump(p);p.with_suffix('.json').write_text(json.dumps(V))
with p.with_suffix('.queries').open('w') as f:
 for x in S:
  A=[X[w] for w in S if w!=x];print(x,len(A),*A,file=f)
print('one-deletion pool',len(V),'vars',C.n,'clauses',len(C.C),'queries',len(S))
