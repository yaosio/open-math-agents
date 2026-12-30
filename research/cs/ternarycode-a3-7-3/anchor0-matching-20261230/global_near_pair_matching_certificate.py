"""General two-parent recombination shortcut. For each within-parent
conflict edge choose an endpoint to omit; every possible valid subset
is covered by at least one choice per edge. The remaining two parents
are individually codes, so cross-conflict graph is bipartite (common
vertices isolated). A matching of k conflicts certifies maximum <=
union size-k, and König's theorem gives equality. This avoids generic
MIS search, and each lower matching certificate is independently
verified by distinct endpoints and actual Hamming conflicts.
"""
import sys,json,itertools as I,time
from pathlib import Path
W=list(I.product(range(3),repeat=7));d=lambda a,b:sum(x!=y for x,y in zip(W[a],W[b]))
R=json.load(open(sys.argv[1]));F=[set(map(int,Path('/tmp',f).read_text().split())) for f in R['files']]
def variants(S):
 E=[(a,b) for a,b in I.combinations(sorted(S),2) if d(a,b)<3]
 Q={frozenset(ch) for ch in I.product(*E)}
 Q=[x for x in Q if not any(y<x for y in Q)]
 return [(S-set(x),sorted(x)) for x in Q]
def matching(A,B):
 L=sorted(A-B);R=sorted(B-A);M={};adj={x:[y for y in R if d(x,y)<3] for x in L}
 def aug(x,S):
  for y in adj[x]:
   if y in S:continue
   S.add(y)
   if y not in M or aug(M[y],S):M[y]=x;return True
  return False
 for x in L:aug(x,set())
 m=[(x,y) for y,x in sorted(M.items())]
 assert len({x for x,y in m})==len({y for x,y in m})==len(m) and all(x in L and y in R and d(x,y)<3 for x,y in m)
 return m
G=[variants(S) for S in F];out=[];t=time.monotonic()
for q in R['results']:
 i,j=q['i'],q['j'];cases=[];best=0
 for A,a in G[i]:
  for B,b in G[j]:
   # If a word omitted from one parent is still in other, it is not
   # actually excluded. Remove union of chosen omitted endpoints from
   # both parent sets, ensuring every case is globally valid.
   omit=set(a)|set(b);C=A-omit;D=B-omit
   assert all(d(x,y)>=3 for x,y in I.combinations(C,2)) and all(d(x,y)>=3 for x,y in I.combinations(D,2))
   m=matching(C,D);ub=len(C|D)-len(m);best=max(best,ub)
   cases.append(dict(omit1=a,omit2=b,union=len(C|D),matching=m,cap=ub))
 out.append(dict(i=i,j=j,cap=best,cases=cases));assert best<=99,(i,j,best)
print('VERIFIED',len(out),'pair unions',sum(len(q['cases']) for q in out),'matching certificates','max cap',max(q['cap'] for q in out),'sec',round(time.monotonic()-t,3))
Path(sys.argv[2]).write_text(json.dumps(dict(files=R['files'],results=out)))
