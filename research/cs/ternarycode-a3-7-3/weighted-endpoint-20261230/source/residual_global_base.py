"""Exact arbitrary fixed-core completion base, no normalized root.
Full global moment/covariance constraints may then be appended safely.
Only residual pool candidates variable; all fixed codewords and all
outside words are unit fixed. All 100 counts exact."""
from pathlib import Path
from itertools import combinations
from cnf_counter import CNF
import sys
k=int(sys.argv[1]);p=Path('../scratch-cache');v=list(map(int,(p/f'order12-hardpool{k}.txt').read_text().split()));W=v[1:];core=list(map(int,(p/f'order12-hardcore{k}.txt').read_text().split()))
assert len(W)==v[0] and len(set(W))==len(W)
D=lambda x:tuple(x//3**i%3 for i in range(6,-1,-1));hd=lambda a,b:sum(x!=y for x,y in zip(D(a),D(b)))
assert all(hd(a,b)>=3 for a,b in combinations(core,2));assert set(W)=={w for w in range(2187) if all(hd(w,c)>=3 for c in core)}
Y=[730+j for j in range(2187)];C=CNF(2916);S=set(core);P=set(W)
for i,v in enumerate(Y):
 if i in S:C.add(v)
 elif i not in P:C.add(-v)
for i in range(729):
 q=Y[3*i:3*i+3]
 for v in q:C.add(-v,i+1)
 C.add(-i-1,*q)
 for a,b in combinations(q,2):C.add(-a,-b)
for a,b in combinations(W,2):
 if hd(a,b)<3:C.add(-Y[a],-Y[b])
C.exact_groups([[Y[x]] for x in W],100-len(core))
# symmetry of fixed core/pool, ordinary lex leader, exact equality chain
from itertools import permutations
P0=list(permutations(range(3)));pi=[3,4,2,1,0,5,6];ss=[5,5,4,2,2,3,0]
def g(x):
 d=D(x);b=[0]*7
 for i in range(7):b[pi[i]]=P0[ss[i]][d[i]]
 return sum(b[j]*3**(6-j) for j in range(7))
assert {g(x) for x in W}==set(W) and {g(x) for x in core}==set(core)
perm={x:x for x in W}
for it in range(1,12):
 perm={x:g(y) for x,y in perm.items()};e=C.true
 for x in W:
  a,b=Y[x],Y[perm[x]]
  if a==b:continue
  C.add(-e,a,-b);z=C.var();C.add(-z,e);C.add(-z,-a,b);C.add(-z,a,-b);C.add(-e,-a,-b,z);C.add(-e,a,b,z);e=z
C.dump(p/f'residual-global{k}-base.cnf')
(p/f'residual-global{k}-yvars.txt').write_text(''.join(' '.join(map(str,Y[3*i:3*i+3]))+'\n' for i in range(729)))
print('base',k,len(core),len(W),C.n,len(C.C))
