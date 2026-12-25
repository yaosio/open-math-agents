"""Exact labeled graph count for a union of completed arbitrary-free-row
families, plus all reachability-equivalent guard supersets of frozen cores.
All start/goal pairs covered by the exact threshold portfolio. Avoid adding
overlapping family counts: count union of product boxes by membership masks.
"""
from itertools import combinations,product
from functools import lru_cache
from collections import Counter
from math import prod
from pathlib import Path
import sys,time
n=7;N=1<<n;F=3**(n-1)+1
T=[sum(1<<u for u in range(N)if u>>(p//2)&1==p%2)for p in range(2*n)]
OLD=[T[e^1]for e in range(2*n)]
def row_options(e):
 P=[j for j in range(n)if j!=e//2];out=[]
 for a in product(range(3),repeat=n-1):
  q=0
  for j,s in zip(P,a):
   if s:q|=T[2*j+s-1]
  out.append(q&OLD[e])
 out.append(OLD[e]);assert len(set(out))==F
 return out
opt=[row_options(e)for e in range(2*n)]
def read(p):
 M=[0]*(2*n)
 for l in Path(p).read_text().splitlines():
  a,b=map(int,l.split());M[b]|=T[a]&OLD[b]
 return M
def reach(M):
 R=[1<<u for u in range(N)]
 for e,m in enumerate(M):
  while m:
   b=m&-m;u=b.bit_length()-1;m^=b
   R[u]|=1<<(u^(1<<(e//2)))
 for k in range(N):
  b=1<<k;x=R[k]
  for u in range(N):
   if R[u]&b:R[u]|=x
 return R
def boxes(M,k):
 out=[]
 for K in combinations(range(2*n),k):
  B=[0 if e in K else M[e]for e in range(2*n)];R=reach(B);a=[]
  for e in range(2*n):
   if e in K:a.append(frozenset(range(F)));continue
   allowed=sum(1<<u for u in range(N)if R[u]>>(u^(1<<(e//2)))&1 and OLD[e]>>u&1)
   assert B[e]&~allowed==0
   z=frozenset(i for i,m in enumerate(opt[e])if (m&B[e])==B[e] and not(m&~allowed));assert z
   a.append(z)
  out.append(tuple(a))
 return out
def count(B):
 M=len(B);allb=(1<<M)-1
 order=sorted(range(2*n),key=lambda e:len({tuple(sorted(x[e]))for x in B}),reverse=True)
 cols=[]
 for e in order:
  c=Counter()
  for j in range(F):
   m=sum(1<<i for i,b in enumerate(B)if j in b[e])
   if m:c[m]+=1
  cols.append(c)
 allsuffix=[0]*(len(order)+1);allsuffix[-1]=allb
 for j in range(len(order)-1,-1,-1):
  allsuffix[j]=allsuffix[j+1]&sum(1<<i for i,b in enumerate(B)if len(b[order[j]])==F)
 @lru_cache(None)
 def rec(j,active):
  if not active:return 0
  if active&allsuffix[j]:return F**(len(order)-j)
  group=Counter()
  for m,w in cols[j].items():
   z=active&m
   if z:group[z]+=w
  return sum(w*rec(j+1,z)for z,w in group.items())
 total=rec(0,allb)
 return total,rec.cache_info()
if __name__=='__main__':
 k=int(sys.argv[1]);B=[];t=time.monotonic()
 for f in sys.argv[2:]:
  z=boxes(read(f),k);P=[prod(map(len,b))for b in z];total,info=count(z)
  print(f,'templates',len(z),'max box',max(P),'sum boxes',sum(P),'union labeled',total,'cache',info,'seconds',time.monotonic()-t,flush=True)
  B.extend(z)
 if len(sys.argv)>3:
  total,info=count(B)
  print('combined exact union labeled',total,'boxes',len(B),'cache',info,'seconds',time.monotonic()-t,flush=True)
