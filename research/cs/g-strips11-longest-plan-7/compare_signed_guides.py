"""Exact literal-rule isomorphism under variable permutations/complements,
including time reversal. Invariants prune, then exhaustively check all
compatible signed bijections. Input numerical literal IDs."""
from pathlib import Path
import sys
def read(f):
 return frozenset(tuple(map(int,l.split()))for l in Path(f).read_text().splitlines())
def rev(A):
 return frozenset((p if p//2!=e//2 else e,e^1)for p,e in A)
def iso(A,B,n=7):
 if len(A)!=len(B):return None
 def sig(G):
  return [(sum(p==v for p,e in G),sum(e==v for p,e in G),int((v,v^1)in G),int((v^1,v)in G))for v in range(2*n)]
 a,b=sig(A),sig(B)
 opts=[[j^s for j in range(0,2*n,2)for s in (0,1)if a[2*i]==b[j^s] and a[2*i+1]==b[(j^s)^1]]for i in range(n)]
 order=sorted(range(n),key=lambda i:len(opts[i]))
 m=[None]*(2*n)
 def rec(k,used):
  if k==n:return tuple(m)
  i=order[k]
  for v in opts[i]:
   if used>>(v//2)&1:continue
   m[2*i]=v;m[2*i+1]=v^1
   if all((m[p],m[e])in B for p,e in A if m[p]!=None and m[e]!=None):
    r=rec(k+1,used|1<<(v//2))
    if r is not None:return r
   m[2*i]=m[2*i+1]=None
  return None
 return rec(0,0)
A=read(sys.argv[1])
for f in sys.argv[2:]:
 try:B=read(f)
 except (ValueError,FileNotFoundError):continue
 z=iso(A,B);r=iso(A,rev(B));print(f,'direct',z,'reverse',r)
