"""Enumerate compatible actual-word sets that block every deficient vertex
of a conditional rank dual. The dual upper is <100; any such blocker set
cannot appear in a 100-code within the fixed pool. Enumerate small sets
by most-constrained deficit; disjoint blocker-support packing gives a
safe lower bound, and branching excludes earlier choices for dedup.
Capped search emits only individually valid masks.
"""
import sys,json,itertools as I,time
from pathlib import Path
W=list(I.product(range(3),repeat=7));D=json.load(open(sys.argv[1]));V=D['words'];N=len(V);ALL=(1<<N)-1
def dist(i,j):return sum(a!=b for a,b in zip(W[V[i]],W[V[j]]))
K=[sum(1<<j for j in range(N) if i!=j and dist(i,j)<3) for i in range(N)];A=[ALL^(k|(1<<i)) for i,k in enumerate(K)]
def bits(q):
 while q:
  p=q&-q;q-=p;yield p.bit_length()-1
R=json.load(open(sys.argv[2]));seen={};stats=[]
for j,r in enumerate(R):
 U=sum(1<<i for i in r['deficient']);m=len(r['words']);limit=m+1;nodes=0;cap=False;local=set();start=time.monotonic()
 def dfs(U,P,S):
  global nodes,cap
  nodes+=1
  if nodes>250000 or time.monotonic()-start>8:cap=True;return
  if not U:
   # Minimize by deletion; actual word compatibility preserved.
   T=list(S)
   for w in list(T):
    Q=0
    for v in T:
     if v!=w:Q|=K[v]
    if not (orig&~Q):T.remove(w)
   q=tuple(sorted(T));local.add(q);seen.setdefault(q,j);return
  k=limit-len(S)
  if k<=0:return
  supports=[(K[y]&P).bit_count() for y in bits(U)]
  if min(supports)==0:return
  # Distinct support packing: each disjoint support requires a new choice.
  L=sorted((K[y]&P for y in bits(U)),key=int.bit_count);used=0;lb=0
  for v in L:
   if not(v&used):used|=v;lb+=1
  if lb>k:return
  # Choose most constrained uncovered vertex.
  Q=L[0]
  order=sorted(bits(Q),key=lambda x:(K[x]&U).bit_count(),reverse=True)
  for x in order:
   if cap:return
   P^=1<<x
   dfs(U&~K[x],P&A[x],S+[x])
 orig=U;P=ALL
 # All valid blockers must have some contribution.
 P=sum(1<<i for i in range(N) if K[i]&U)
 dfs(U,P,[])
 stats.append(dict(dual=j,original=m,radius=limit,nodes=nodes,cap=cap,masks=len(local)))
 print('dual',j,'original',m,'limit',limit,'nodes',nodes,'cap',cap,'masks',len(local),'global',len(seen),flush=True)
 # Limit archive and solver size; no need millions of masks.
 if len(seen)>20000:break
Path(sys.argv[3]).write_text(json.dumps(dict(masks=[dict(words=q,dual=j) for q,j in seen.items()],stats=stats)))
print('END',len(seen),'sizes',{k:sum(len(q)==k for q in seen) for k in set(map(len,seen))},flush=True)
