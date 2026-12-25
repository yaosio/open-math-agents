"""Enumerate connected undirected multigraphs with m edges (loops allowed),
no isolated vertices, up to relabeling; count canonical conditional-graph
configurations by exact weak literal components. Edge labels are variables.
Bridge-block theorem gives disjoint graph-family exclusions without search.
"""
from itertools import permutations,product
from functools import lru_cache
from math import factorial,prod
from collections import Counter,defaultdict
import json,sys
from pathlib import Path
def canon(E):
 n=max(max(x)for x in E)+1
 A=[[0]*n for _ in range(n)]
 for u,v in E:A[u][v]+=1;A[v][u]+=u!=v
 d=[sum(A[i])+A[i][i]for i in range(n)]
 color=[(d[i],A[i][i])for i in range(n)]
 for _ in range(n):
  keys=[(color[i],tuple(sorted((color[j],A[i][j])for j in range(n)if A[i][j])))for i in range(n)]
  D={x:k for k,x in enumerate(sorted(set(keys)))};c=[D[x]for x in keys]
  if c==color:break
  color=c
 bins=defaultdict(list)
 for i,c in enumerate(color):bins[c].append(i)
 choices=[list(permutations(bins[k])) for k in sorted(bins)]
 best=None;aut=0
 for q in product(*choices):
  p=[v for t in q for v in t];inv=[0]*n
  for i,j in enumerate(p):inv[j]=i
  z=tuple(sorted((min(inv[u],inv[v]),max(inv[u],inv[v]))for u,v in E))
  if best is None or z<best:best=z;aut=1
  elif z==best:aut+=1
 return best,aut
@lru_cache(None)
def connected_topologies(m):
 if m==1:return {((0,0),):1,((0,1),):2}
 out={}
 for E in connected_topologies(m-1):
  n=max(max(x)for x in E)+1
  for u in range(n):
   for v in range(u,n+1):
    p,q=canon(E+((u,v),));out[p]=q
 return out
@lru_cache(None)
def total(B):
 return prod(prod(1+k for k in Counter(p//2 for p in B if p//2!=e//2).values())+1 for e in B)
@lru_cache(None)
def connected(B):
 if len(B)<=1:return total(B)
 r=total(B);n=len(B)
 for m in range(1,(1<<n)-1,2):
  C=tuple(B[j]for j in range(n)if m>>j&1);D=tuple(B[j]for j in range(n)if not m>>j&1)
  r-=connected(C)*total(D)
 return r
def bins(E):
 V=[[]for _ in range(max(max(x)for x in E)+1)]
 for i,(u,v)in enumerate(E):V[u].append(2*i);V[v].append(2*i+1)
 return V
def count(E,aut):
 m=len(E);V=bins(E)
 # Permute edge labels, orient signed endpoints, divide vertex and
 # parallel-edge automorphisms and each loop's endpoint reversal.
 divisor=aut*prod(factorial(k)for k in Counter(E).values())*2**sum(u==v for u,v in E)
 z=factorial(m)*2**m;assert z%divisor==0,(E,aut,divisor,z)
 raw=prod(connected(tuple(B))for B in V)
 return z//divisor*raw
def bound(E):
 m=len(E);n=max(max(x)for x in E)+1
 def reach(s,excluded):
  R={s}
  while True:
   B=R|{v for i,(u,v)in enumerate(E)if i not in excluded and u in R}|{u for i,(u,v)in enumerate(E)if i not in excluded and v in R}
   if B==R:return R
   R=B
 bridges={i for i,(u,v)in enumerate(E)if u!=v and v not in reach(u,{i})}
 M=[0,1,3,7,15,29,39,127];ring=[0,1,3,5,7,9,11,50]
 ans=2*len(bridges);U=set(range(n))
 while U:
  C=reach(min(U),bridges);U-=C
  edges=[(u,v)for i,(u,v)in enumerate(E)if i not in bridges and u in C and v in C];k=sum(int(u in C)+int(v in C)for i,(u,v)in enumerate(E)if i in bridges);d=Counter(x for e in edges for x in e)
  isring=bool(edges)and all(d[v]==2 for v in C);ans+=(k+1)*(ring[len(edges)]if isring else M[len(edges)])
 return ans
def brute(n):
 rows=[]
 for e in range(2*n):rows.append([sum(x)for x in product(*[[0,1<<(2*j),1<<(2*j+1)]for j in range(n)if j!=e//2])]+[1<<(e^1)])
 h=Counter()
 for a in product(*rows):
  ds=list(range(2*n))
  def root(x):
   while ds[x]!=x:x=ds[x]
   return x
  for e,q in enumerate(a):
   if q==1<<(e^1):continue
   for p in range(2*n):
    if q>>p&1:ds[root(p)]=root(e)
  comp={x:i for i,x in enumerate(sorted(set(root(i)for i in range(2*n))))}
  E=[(comp[root(2*i)],comp[root(2*i+1)])for i in range(n)]
  seen={0}
  while True:
   q=seen|{v for x,v in E if x in seen}|{x for x,v in E if v in seen}
   if q==seen:break
   seen=q
  if len(seen)==len(comp):h[canon(tuple(E))[0]]+=1
 return h
if __name__=='__main__':
 for n in range(1,8):
  A=connected_topologies(n);h={E:count(E,a)for E,a in A.items()}
  if n<=3:
   b=brute(n);assert h==b or {k:v for k,v in h.items()if v}==b,(n,h,b)
   print('explicit match',n,len(b),sum(b.values()),flush=True)
  cuts=[E for E in A if bound(E)<51]
  print(n,'topologies',len(A),'graphs',sum(h.values()),'bridge bound cut shapes',len(cuts),'graphs',sum(h[e]for e in cuts),flush=True)
  if n==7:
   R=[(h[E],bound(E),E)for E in A];R.sort();Path('complement-incidence-n7.json').write_text(json.dumps(R))
   c=Counter((len(set(x for e in E for x in e)),len(E)-len(set(x for e in E for x in e))+1)for E in A)
   print('topology by rank',dict(c),'excluded weights',sum(h[e]for e in cuts))
