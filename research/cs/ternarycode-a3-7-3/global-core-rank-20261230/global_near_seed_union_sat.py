import sys, itertools as I, json, subprocess, time
from pathlib import Path
from cnf_counter import CNF
sys.setrecursionlimit(10000)
W=list(I.product(range(3),repeat=7)); V=sorted(set().union(*(set(map(int,Path(f).read_text().split())) for f in sys.argv[2:])))
C=CNF(len(V)); C.add(C.count(list(range(1,len(V)+1)),100))
for i,j in I.combinations(range(len(V)),2):
 if sum(a!=b for a,b in zip(W[V[i]],W[V[j]]))<3:C.add(-i-1,-j-1)
F=Path(sys.argv[1]);C.dump(F);F.with_suffix('.json').write_text(json.dumps(V))
print('union',len(V),'variables',C.n,'clauses',len(C.C),flush=True)
