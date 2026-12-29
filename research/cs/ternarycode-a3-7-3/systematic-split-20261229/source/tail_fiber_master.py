"""Global exhaustive tail-count / literal-prefix separation in each triple/no-triple branch."""
from itertools import product,combinations,permutations
from collections import defaultdict
from pathlib import Path
from cnf_counter import CNF
from no_triple_lines import lines
import json,time,sys,subprocess
T=list(product(range(3),repeat=4));P=list(product(range(3),repeat=3));F=[p+y for p in P for y in T] # projection-major P then tail; ids standard base3
ti={y:i for i,y in enumerate(T)};N=[{j for j,z in enumerate(T) if sum(a!=b for a,b in zip(y,z))==1} for y in T]
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
def ball(w):
 yield w
 for i in range(7):
  for v in range(3):
   if v!=w[i]:yield w[:i]+(v,)+w[i+1:]
def build(cap,mins=None,maxs=None):
 M=CNF(0);C=CNF(0);Z=[[M.var() for k in range(cap)] for y in T];ZZ=[[C.var() for k in range(cap)] for y in T];assert Z==ZZ
 for i in range(81):
  for k in range(1,cap):M.add(-Z[i][k],Z[i][k-1]);C.add(-Z[i][k],Z[i][k-1])
 for x in Z[0]:M.add(x);C.add(x)
 M.exact_groups([[x] for row in Z for x in row],100)
 for i in range(81):
  A=[x for j in sorted(N[i]) for x in Z[j]]
  for k in range(1,cap+1):M.add(-Z[i][k-1],-M.count(A,28-7*k))
  if cap==3:
   G=[Z[j][2] for j in sorted(N[i])]
   M.atmost(G,7);M.add(-Z[i][0],-M.count(G,5));M.add(-Z[i][1],-M.count(G,3))
 # Exact suffix slice bounds; no-triple 4D slice <=6 (three fixed tail).
 for k,cap0 in [(1,38),(2,18),(3,6 if cap==2 else 9)]:
  for cc in combinations(range(4),k):
   for v in product(range(3),repeat=k):
    A=[x for i,y in enumerate(T) if all(y[j]==s for j,s in zip(cc,v)) for x in Z[i]]
    M.atmost(A,cap0)
    if k==1:M.add(M.count(A,24))
 if cap==3:
  # Adjacent full fibers have 3-periodic line color, so full rectangles impossible.
  S=set()
  for a,b in combinations(range(81),2):
   if hd(T[a],T[b])==2:S.add(tuple(sorted({a,b}|(N[a]&N[b]))))
  for q in S:M.add(*[-Z[i][2] for i in q])
  full=[z[2] for z in Z]
  if mins is not None:M.add(M.count(full,mins))
  if maxs is not None:M.atmost(full,maxs)
 # Anchor suffix 0000 and codewords 0000000,1110000 (+2220000 if full).
 anchors=[(i,i,i,0,0,0,0) for i in range(cap)];V=[w for w in F if w in anchors or all(hd(w,a)>=3 for a in anchors)]
 X={w:C.var() for w in V}
 for a in anchors:C.add(X[a])
 for i,y in enumerate(T):
  q=[X[p+y] for p in P if p+y in X]
  C.atmost(q,cap)
  for k,z in enumerate(Z[i],1):
   u=C.count(q,k);C.add(-z,u);C.add(z,-u)
 G=defaultdict(list)
 for w,x in X.items():
  for v in ball(w):G[v].append(x)
 pairs=set()
 for q in G.values():pairs.update(tuple(sorted((-x,-y))) for x,y in combinations(q,2))
 for q in sorted(pairs):C.add(*q)
 if cap==2:
  for a,b,c in lines():
   if all(F[i] in X for i in (a,b,c)):C.add(*[-X[F[i]] for i in (a,b,c)])
 return M,C,Z,X
if __name__=='__main__':
 cap=int(sys.argv[1]);mins=int(sys.argv[2]) if len(sys.argv)>2 else None;maxs=int(sys.argv[3]) if len(sys.argv)>3 else None
 M,C,Z,X=build(cap,mins,maxs);tag=f'cap{cap}-{mins}-{maxs}';M.dump(f'/tmp/a373-tail-{tag}-master.cnf');C.dump(f'/tmp/a373-tail-{tag}-sign.cnf')
 Path(f'/tmp/a373-tail-{tag}.slots').write_text(' '.join(str(z) for row in Z for z in row)+'\n')
 json.dump(dict(Z=Z,X=[(w,x) for w,x in X.items()]),open(f'/tmp/a373-tail-{tag}-map.json','w'))
 print(tag,'master',M.n,len(M.C),'sign',C.n,len(C.C),'words',len(X),flush=True)
