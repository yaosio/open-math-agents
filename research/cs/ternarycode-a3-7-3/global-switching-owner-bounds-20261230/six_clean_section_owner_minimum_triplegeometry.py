"""Exact abstract owner-block graph relaxation for ANY number of high cells.
Use complete clean q1/q2 type graph and set-owner overlap signatures. For six
distinct axes, each marked high cell matches <=3 axes, each selected q1/q2
section has1/2 owners; owner intersection size <=1 for every known pair.
Compute min possible number of distinct marked literal cells across all six
known sections, independent of number of global high cells.
"""
import sys,itertools
from collections import defaultdict,Counter
from functools import lru_cache
E=defaultdict(set)
for l in open(sys.argv[1]):
 if l.startswith('edge '):
  _,a,b,*rest=l.split();E[int(a),int(b)].add(0)
for l in open(sys.argv[2]):
 if not l.startswith('edge '):continue
 a,b,*z,n=map(int,l.split()[1:]);ka=1+(a>=92);kb=1+(b>=92);r=ka+kb
 rows=[[] for _ in range(r)]
 for c in z:
  ds=[]
  for _ in range(r):ds.append(c%5);c//=5
  assert c==0
  for i,x in enumerate(ds[::-1]):rows[i].append(x)
 ov=sum(rows[i]==rows[j] for i in range(ka) for j in range(ka,r));assert ov<2
 E[a,b].add(ov)
P=defaultdict(set);loops=set()
for (a,b),s in E.items():
 if a==b:loops.add(a)
 else:P[a].add(b);P[b].add(a)
cliques=[]
def bk(R,C,X):
 if not C and not X:cliques.append(tuple(sorted(R)));return
 u=max(C|X,key=lambda x:len(C&P[x]))
 for v in list(C-P[u]):
  bk(R+[v],C&P[v],X&P[v]);C.remove(v);X.add(v)
bk([],set(P),set());cliques.extend((a,) for a in loops if not P[a])
M=set()
for C in cliques:
 if not(set(C)&loops) and len(C)<6:continue
 def rec(at,A,left):
  if at==len(C):
   if left==0 and sum(a<92 for a in A)<=3 and (sum(a<92 for a in A)<3 or all(a==13 for a in A if a<92)):M.add(tuple(A))
   return
  a=C[at];mx=left if a in loops else min(1,left)
  for n in range(mx+1):rec(at+1,A+[a]*n,left-n)
 rec(0,[],6)
print('maximal class cliques',len(cliques),'six type multisets',len(M),flush=True)
pairs=list(itertools.combinations(range(6),2));bit={p:1<<i for i,p in enumerate(pairs)}
blocks=[]
for k in (2,3):
 for B in itertools.combinations(range(6),k):
  mask=sum(bit[p] for p in itertools.combinations(B,2));blocks.append((B,mask,k-1))
def packing(A):
 q=tuple(1+(a>=92) for a in A);allowed=required=0
 for i,j in pairs:
  s=E[A[i],A[j]]
  if not s:return None
  if 1 in s:allowed|=bit[i,j]
  if 0 not in s:required|=bit[i,j]
 V=[(B,m,v) for B,m,v in blocks if m&allowed==m]
 by=defaultdict(list)
 for B,m,v in V:
  for b in bit.values():
   if b&m:by[b].append((B,m,v))
 # Once all required edges covered, adding any optional compatible blocks
 # minimizes owner count. Enumerate increasing block index to avoid repeats.
 @lru_cache(None)
 def optional(at,used,rem):
  best=0
  for i in range(at,len(V)):
   B,m,v=V[i]
   if used&m or not all(rem[j] for j in B):continue
   s=list(rem)
   for j in B:s[j]-=1
   best=max(best,v+optional(i+1,used|m,tuple(s)))
  return best
 @lru_cache(None)
 def mandatory(used,rem):
  missing=required&~used
  if not missing:return optional(0,used,rem)
  b=missing&-missing;best=-1000
  for B,m,v in by[b]:
   if used&m or not all(rem[j] for j in B):continue
   s=list(rem)
   for j in B:s[j]-=1
   best=max(best,v+mandatory(used|m,tuple(s)))
  return best
 v=mandatory(0,q)
 return None if v<0 else sum(q)-v
hist=Counter();best=[]
for A in sorted(M):
 z=packing(A)
 if z is None:continue
 hist[z]+=1
 if not best or z<best[0][0]:best=[(z,A)]
 elif z==best[0][0]:best.append((z,A))
print('minimum owner histogram',sorted(hist.items()),'min examples',best[:6])
