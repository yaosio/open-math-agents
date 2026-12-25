"""Necessary frequency/profile constraints from Davies (2026), adapted to
11 symbols at target100 using known optimal lengths through n=10.
Generate a bounded local neighborhood of whole pivot-block MULTISETS.
No fixed order inside blocks; no global claim."""
import itertools,functools,time,json
from pathlib import Path
F=(0,1,3,7,12,19,28,39,52,66,83)
@functools.lru_cache(maxsize=None)
def passes(v):
 n=len(v)
 if not n:return True
 if v[0]<1:return False
 T=sum(v)
 if n<len(F) and T<F[n]:return False
 if n>1:
  f=F[n-1]
  if any(r*(T-r-f+n-1)<f+n-1 for r in v):return False
  for i in range(n):
   u=tuple(sorted(v[j]-(j>i)for j in range(n)if j!=i))
   if not passes(u):return False
 return True

def lengths(n,total,lo,hi):
 if n==0:
  if total==0:yield ()
  return
 for r in range(max(lo,total-hi*(n-1)),min(hi,total//n)+1):
  for t in lengths(n-1,total-r,r,hi):yield (r,)+t

def templates(w,piv):
 A=sorted(set(w)-{piv});idx={x:i for i,x in enumerate(A)};B=[[0]*len(A)];orders=[[]]
 for x in w:
  if x==piv:B.append([0]*len(A));orders.append([])
  else:B[-1][idx[x]]+=1;orders[-1].append(idx[x])
 return B,orders
def canon(B):
 C=tuple(sorted(tuple(col)for col in zip(*B)));D=tuple(sorted(col[::-1]for col in C))
 return min(C,D)
def uncanon(C):return list(map(list,zip(*C)))
def allsubset(v):
 n=len(v);res=[True]*(1<<n)
 for S in range(1,1<<n):
  c=tuple(sorted(v[i]for i in range(n)if S>>i&1));res[S]=passes(c)
 return res
def screen(B,level=1):
 n=len(B[0]);r=len(B)-1;M=(1<<n)-1;total=[sum(row[i]for row in B)for i in range(n)]
 full=tuple(sorted(total+[r]))
 if sum(full)!=100 or full[0]!=r or not passes(full):return False
 if sum(B[0])>100-r-F[n] or sum(B[-1])>100-r-F[n]:return False
 P=[[0]*n]
 for row in B:P.append([a+b for a,b in zip(P[-1],row)])
 if not passes(tuple(sorted(P[-2])))or not passes(tuple(sorted(total[i]-B[0][i]for i in range(n)))):return False
 for j in range(r-1):
  left=P[j+1];right=[total[i]-P[j+2][i]for i in range(n)]
  if level==0:
   # pure subset length check before the deeper profile test
   for S in range(1<<n):
    k=S.bit_count()
    if sum(left[i]for i in range(n)if S>>i&1)<F[k] and sum(right[i]for i in range(n)if not(S>>i&1))<F[n-k]:return False
  else:
   L=allsubset(left);R=allsubset(right)
   if any(not L[S]and not R[M^S]for S in range(1<<n)):return False
 return True
if __name__=='__main__':
 import sys
 if '--profiles'in sys.argv:
  C=[v for v in lengths(11,100,5,17)if v[0]<=7];from collections import Counter
  print('basic',Counter(v[0]for v in C),flush=True);print('recursive',Counter(v[0]for v in C if passes(v)),passes.cache_info(),flush=True)
  raise SystemExit
 raw={};bytype={}
 paths=['board-3040106-0.txt','board-3057113-0.txt','one-board-3040106-0-101.txt','one-board-3057113-0-101.txt','profile-origin-35.txt']
 for src in paths:
  w=list(map(int,Path(src).read_text().split()))
  for piv in sorted(set(w)):
   r=w.count(piv)
   if r!=min(w.count(y)for y in set(w)) or r<5 or r>7:continue
   B,O=templates(w,piv);n=len(B[0]);R=len(B)
   def add(C,typ):
    K=canon(C)
    if K not in raw:raw[K]=(src,piv,typ);bytype[typ]=bytype.get(typ,0)+1
   if len(w)==100:
    add(B,'base')
    for j in range(R):
     for a in range(n):
      if not B[j][a]:continue
      for k in (j-1,j+1):
       if k<0 or k>=R:continue
       C=[row[:]for row in B];C[j][a]-=1;C[k][a]+=1;add(C,'single transfer')
    for j in range(R-1):
     for a in range(n):
      if not B[j][a]:continue
      for b in range(n):
       if a==b or not B[j+1][b]:continue
       C=[row[:]for row in B];C[j][a]-=1;C[j][b]+=1;C[j+1][b]-=1;C[j+1][a]+=1;add(C,'adjacent swap multiset')
   elif len(w)==101:
    for j in range(R):
     for a in range(n):
      if B[j][a]:
       C=[row[:]for row in B];C[j][a]-=1;add(C,'delete one from 101')
 print('raw templates',len(raw),'by type',bytype,flush=True);t=time.monotonic()
 cheap=[k for k in raw if screen(uncanon(k),0)];print('length-cuts survive',len(cheap),'seconds',time.monotonic()-t,flush=True)
 exact=[k for k in cheap if screen(uncanon(k),1)]
 print('frequency-cuts survive',len(exact),'seconds',time.monotonic()-t,'cache',passes.cache_info(),flush=True)
 Path('block-survivors.json').write_text(json.dumps([{'rows':uncanon(k),'source':raw[k]}for k in exact]))
