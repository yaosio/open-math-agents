"""Classify local support-five stars around a missing projected tail.
Five outlier tails e_i selected, all twenty e_i-e_j plane tails present.
Exact list-coloring of erased prefixes, with no no-triple assumption."""
from itertools import combinations,product,permutations
from collections import Counter
import time,json
E=[tuple(int(i==j) for i in range(5)) for j in range(5)]
R=[tuple((a-b)%3 for a,b in zip(x,y)) for i,x in enumerate(E) for j,y in enumerate(E) if i!=j]
P=list(product(range(3),repeat=2));hd=lambda x,y:sum(a!=b for a,b in zip(x,y))
adj=[[j for j,y in enumerate(R) if j!=i and hd(x,y)==2] for i,x in enumerate(R)]
def solve(S):
 dom=[]
 for r in R:
  q=0
  for i,p in enumerate(P):
   if all(hd(p,y)+hd(r,e)>=3 for y,e in zip(S,E)):q|=1<<i
  dom.append(q)
 n=0
 def dfs(d):
  nonlocal n;n+=1
  while True:
   if not all(d):return None
   change=False
   for i,a in enumerate(d):
    if a.bit_count()==1:
     for j in adj[i]:
      b=d[j]&~a
      if b!=d[j]:d[j]=b;change=True
   if not change:break
  if not all(d):return None
  I=[i for i,x in enumerate(d) if x.bit_count()>1]
  if not I:return [P[x.bit_length()-1] for x in d]
  k=min(I,key=lambda i:(d[i].bit_count(),-len(adj[i])))
  x=d[k]
  while x:
   a=x&-x;x-=a;dd=d.copy();dd[k]=a
   r=dfs(dd)
   if r is not None:return r
  return None
 v=dfs(dom);return v,n
def canon(S):
 return min(tuple(sorted((a[x[0]],b[x[1]]) for x in S)) for a,b in product(permutations(range(3)),repeat=2)) if False else min(tuple(sorted((a[x[i]],b[x[1-i]]) for x in S)) for i in (0,1) for a,b in product(permutations(range(3)),repeat=2))
J={}
for S in combinations(P,5):J[canon(S)]=J.get(canon(S),0)+1
out=[];t=time.monotonic()
for S,m in sorted(J.items()):
 V,n=solve(S)
 print('prefix shape',S,'multiplicity',m,'lift',V is not None,'nodes',n,flush=True)
 if V:
  C=[p+e for p,e in zip(S,E)]+[p+r for p,r in zip(V,R)]
  assert all(hd(x,y)>=3 for x,y in combinations(C,2))
 out.append(dict(shape=S,count=m,possible=V is not None,witness=V,nodes=n))
print('shapes',len(out),'total',sum(x['count'] for x in out),'feasible',sum(x['count'] for x in out if x['possible']),'seconds',time.monotonic()-t)
json.dump(out,open('/tmp/a373-support5-fullstar-prefix.json','w'))
