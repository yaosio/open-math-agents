"""WLOG largest-fiber disjunction without nominating an exceptional axis.
Fix prefix000 and a tail-distance-three anchor pair 0000,1110.
Enumerate all length4 d>=3 cliques of size5..8 containing that pair,
quotient by the complete tail Hamming-isometry group.
"""
import itertools,json,sys
from cnf_counter import CNF
P=tuple(itertools.product(range(3),repeat=4));W=list(itertools.product(range(3),repeat=7));X={w:i+1 for i,w in enumerate(W)}
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
T=(0,1,2);z=(0,)*4;b=(1,1,1,0);pair=(0,0,0)+b
good=[w for w in P if D(w,z)>=3 and D(w,b)>=3];assert len(good)==27
perms=tuple(itertools.permutations(range(4)));signs=tuple(itertools.product((1,2),repeat=4))
def key(A):
 return min(tuple(sorted(tuple(s[j]*(w[p[j]]-r[p[j]])%3 for j in range(4)) for w in A)) for r in A for p in perms for s in signs)
types={};raw={h:0 for h in range(5,9)}
def dfs(A,L):
 H=len(A)
 if H>=5:raw[H]+=1;types.setdefault((H,key(A)),tuple(sorted(A)))
 if H==8:return
 for i,w in enumerate(L):dfs(A+(w,),[v for v in L[i+1:] if D(v,w)>=3])
dfs((z,b),good)
assert raw=={5:250,6:134,7:42,8:14}
counts={h:sum(k[0]==h for k in types) for h in range(5,9)}
assert counts=={5:5,6:4,7:1,8:1}
d=json.load(open(sys.argv[1]));mapping=json.load(open(sys.argv[2]));C=CNF(d['nv']);sels=[];archive=[]
occ={(tuple(T),tuple(y)):u for T,y,u in mapping['occ'] if len(T)==3}
for (H,k),A in types.items():
 words=[(0,0,0)+w for w in A];assert ((0,)*7 in words and pair in words)
 sel=C.var();sels.append(sel)
 for w in words:C.add(-sel,X[w])
 if H<8:
  for u in occ.values():C.add(-sel,-u[H])
 archive.append((sel,H,T,pair,words))
C.add(*sels);C.dump(sys.argv[3])
json.dump(dict(nv=C.n,nc=len(C.C),reps=archive),open(sys.argv[3]+'.meta','w'))
print('literal rooted',raw,'complete full isometry orbits',counts,'selectors',len(sels),'clauses',len(C.C),flush=True)
