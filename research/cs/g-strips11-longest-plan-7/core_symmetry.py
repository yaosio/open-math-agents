"""Exact canonical signed-literal digraph (coordinate/sign symmetry and time reversal)."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict
import sys
def normalize(A,n):
 inc=[set()for e in range(2*n)]
 for p,e in A:
  if p!=e:inc[e].add(p)
 for e,g in enumerate(inc):
  if e^1 in g or any(p^1 in g for p in g):inc[e]={e^1}
 return tuple(sorted((p,e)for e,g in enumerate(inc)for p in g))
def canon(A,n):
 N=2*n;A=normalize(A,n);out=[set()for i in range(N)];ins=[set()for i in range(N)]
 for p,e in A:out[p].add(e);ins[e].add(p)
 def rec(c):
  while True:
   sig=[(c[i],c[i^1],tuple(sorted(c[j]for j in out[i])),tuple(sorted(c[j]for j in ins[i])))for i in range(N)]
   rank={s:k for k,s in enumerate(sorted(set(sig)))};d=tuple(rank[s]for s in sig)
   if len(set(c))==len(rank):c=d;break
   c=d
  groups=defaultdict(list)
  for i,v in enumerate(c):groups[v].append(i)
  if len(groups)==N:
   P={i:c[i]for i in range(N)}
   return tuple(P[i^1]for i in sorted(P,key=P.get)),tuple(sorted((P[p],P[e])for p,e in A))
  group=min((g for g in groups.values()if len(g)>1),key=lambda g:(len(g),c[g[0]]))
  Z=[]
  for i in group:
   d=list(c);d[i]=max(c)+1;Z.append(rec(tuple(d)))
  return min(Z)
 return rec((0,)*N)
def rev(A):return tuple((e if p==e^1 else p,e^1)for p,e in A)
if __name__=='__main__':
 k=int(sys.argv[1]);A0=[tuple(sorted(tuple(map(int,l.split()))for l in Path(f).read_text().splitlines()))for f in sys.argv[2:]];n=6
 cores=set(c for A in A0 for i in range(k+1)for c in combinations(A,len(A)-i))
 cl=defaultdict(list);du=defaultdict(list)
 for a in sorted(cores,key=lambda a:(len(a),a)):
  c=canon(a,n);d=min(c,canon(rev(normalize(a,n)),n));cl[c].append(a);du[d].append(a)
 print('raw',len(cores),'up to signed coordinate symmetry',len(cl),'also time reversal',len(du),flush=True)
 Path('core-symmetry-k'+str(k)+'.txt').write_text('\n'.join(' '.join(f'{p},{e}'for p,e in v[0])for v in du.values())+'\n')
