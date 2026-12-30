"""Independent Python replay of the same-special marked-core alignment obstruction.
Input exact complete 92 one-excess 34-section catalog, MSB coordinate convention.
Only two axes fixed: every actual same-special section pair has marked common
third-axis symbol, and both complete sections must share their core.
"""
from itertools import product,combinations,permutations
from collections import Counter,defaultdict
from pathlib import Path
W=list(product(range(3),repeat=6));V=list(product(range(3),repeat=5));I={v:i for i,v in enumerate(V)};hd=lambda a,b:sum(x!=y for x,y in zip(a,b));L=[list(map(int,l.split())) for l in Path('/tmp/a373-astra-one-excess-r2-types.txt').read_text().splitlines()];assert len(L)==92
O=[]
for i,l in enumerate(L):
 C=[W[x] for x in l];assert len(C)==len(set(C))==34 and all(hd(a,b)>=3 for a,b in combinations(C,2));marks=[]
 for p in combinations(range(6),2):
  q=Counter((w[p[0]],w[p[1]]) for w in C);assert len(q)==9 and all(3<=x<=5 for x in q.values());marks.extend((p,y) for y,v in q.items() if v==5)
 assert len(marks)==1;(a,b),(c,d)=marks[0]
 for (j,k,u,v) in ((a,b,c,d),(b,a,d,c)):
  for rootaxis in range(6):
   if rootaxis in (j,k):continue
   other=[i for i in range(6) if i not in(j,k,rootaxis)]
   tail=lambda w:I[((w[j]-u)%3,(w[k]-v)%3,*(w[t] for t in other))]
   for rootval in range(3):
    core=[tail(w) for w in C if w[rootaxis]==rootval];outside=[tail(w) for w in C if w[rootaxis]!=rootval];assert 9<=len(core)<=12 and len(set(core+outside))==34 and 3<=sum(V[x][0]==0 for x in core)<=4;O.append((core,outside))
shift=lambda x,r:I[tuple((a-b)%3 for a,b in zip(V[x],V[r]))];G=[]
for p in permutations(range(1,5)):
 if p[0]==1:continue
 q=(0,)+p
 for s in product((1,2),repeat=5):G.append([I[tuple(s[j]*v[q[j]]%3 for j in range(5))] for v in V])
assert len(G)==576 and len(O)==2208
D=defaultdict(list)
for i,(core,out) in enumerate(O):
 for r in core:
  if V[r][0]==0:
   key=tuple(sorted(shift(x,r) for x in core));D[key].append((i,r,sum(1<<shift(x,r) for x in out)))
counts=Counter();n=0;edges=Counter()
for i,(core,out) in enumerate(O):
 r=min(x for x in core if V[x][0]==0);co=[shift(x,r) for x in core];oo=[shift(x,r) for x in out]
 for g in G:
  key=tuple(sorted(g[x] for x in co));
  if key not in D:continue
  m=sum(1<<g[x] for x in oo)
  for j,r2,m2 in D[key]:
   n+=1;counts[(m&m2).bit_count()]+=1
   if not m&m2:edges[i//24,j//24]+=1
assert n==523 and counts[0]==2 and edges==Counter({(6,24):1,(24,6):1}),(n,counts,edges)
assert not any(edges[a,b] and edges[b,c] and edges[c,a] for a,b,c in product(range(92),repeat=3))
print('Independent replay PASS',n,'alignments, only compatible type edge 6--24, no triangle incl loops. R3 impossible.')
