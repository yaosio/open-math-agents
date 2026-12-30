"""Necessary full-word owner availability from 21 five-prefix supports.
A candidate owner is any 7-word all of whose 21 projected prefixes
are selected in an abstract occupancy profile. This derived Boolean
is NOT a selected codeword. Every occupied prefix needs at least one
candidate owner among its nine extensions. This is a global join
consistency condition; exact overlap marginals alone do not ensure it.
Any true 100-code extends to this model with each owner bit the AND
of its projected bits. Feasible still does not guarantee a simultaneous
exact cover or pairwise compatible actual code.
"""
import sys,json,itertools as I
from collections import defaultdict
m=json.load(open(sys.argv[1]));O={(tuple(T),tuple(q)):u[0] for T,q,u in m['occ'] if len(T)==5};P=list(I.combinations(range(7),5));W=list(I.product(range(3),repeat=7));n=int(sys.argv[2]);C=[];owners=defaultdict(list);A=[]
for w in W:
 n+=1;x=n;A.append(x);V=[]
 for T in P:
  q=tuple(w[j] for j in T);p=O[T,q];owners[T,q].append(x);V.append(p)
 C.append([x,*[-v for v in V]])
 for p in V:C.append([-x,p])
for p,Q in owners.items():
 assert len(Q)==9;C.append([-O[p],*Q])
assert len(C)==2187*22+5103
with open(sys.argv[3],'w') as f:
 print('p cnf',n,len(C),file=f)
 for c in C:print(*c,0,file=f)
json.dump(dict(nv=n,nc=len(C),owner=A),open(sys.argv[3]+'.map','w'))
print('derived owner variables',len(A),'availability clauses',len(C),'not selected codewords')
