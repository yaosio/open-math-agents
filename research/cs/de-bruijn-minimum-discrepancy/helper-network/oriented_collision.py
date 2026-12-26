"""Generate all collision pairs at a given order from the fixed run patterns.
Rational row reduction solves the two means and total length exactly.
No enumeration of ternary words or arbitrary sparse necklaces.
"""
from fractions import Fraction
from itertools import product
from collections import Counter
from math import lcm
from time import monotonic
import sys,json
from rare_collision import lift,add
# Independent explicit word checks, not using cone or relation predicates.
def canon(d):
 # Booth's minimum cyclic rotation in linear time, no materialized
 # rotations or pairwise quadratic comparison.
 n=len(d);D=d+d;i=0;j=1;k=0
 while i<n and j<n and k<n:
  a,b=D[i+k],D[j+k]
  if a==b:k+=1;continue
  if a>b:
   i+=k+1
   if i==j:i+=1
  else:
   j+=k+1
   if j==i:j+=1
  k=0
 return D[min(i,j):min(i,j)+n]
def key(w):
 d=((w[-1]-w[0]-1)%5,)+tuple((a-b)%5 for a,b in zip(w,w[1:]))
 return canon(d)
def free(w):
 seen=0;wit=0
 for a in w:
  if seen>>((a-2)%5)&1:wit|=1<<((a-1)%5)
  seen|=1<<(a%5)
 return seen|wit==31
def make(pat,N,oriented=False):
 b,c,q,I,J,A,B,P,Q,bounded,degree,BD=pat
 bounded=set(map(tuple,bounded))
 types=[(0,a)for a in P]+[(1,a)for a in Q]
 m=len(types)
 if m==0:return
 # Unbounded columns pivot first, minimizing the number of free
 # variables whose ranges grow with N.
 order=sorted(range(m),key=lambda i:types[i]in bounded)
 cols=[(1,lift(a,I)-1,lift(add(a,q+1-z),J)-1) for z,a in (types[i]for i in order)]
 target=[N-2,2-A-lift(c,I),2-B-lift(add(b,1+q),J)]
 rows=[[Fraction(x)for x in row]for row in zip(*cols)]
 for r,t in zip(rows,target):r.append(Fraction(t))
 rank=0;piv=[]
 for j in range(m):
  p=next((i for i in range(rank,3)if rows[i][j]),None)
  if p is None:continue
  rows[rank],rows[p]=rows[p],rows[rank]
  p=rows[rank][j];rows[rank]=[x/p for x in rows[rank]]
  for i in range(3):
   if i!=rank:
    p=rows[i][j];rows[i]=[a-p*b for a,b in zip(rows[i],rows[rank])]
  piv.append(j);rank+=1
  if rank==3:break
 if any(r[-1] for r in rows[rank:]):return
 freevar=[i for i in range(m)if i not in piv]
 assert sum(types[order[i]]not in bounded for i in freevar)==degree
 bounds=[min(N-2,BD)if types[order[i]]in bounded else N-2 for i in freevar]
 eq=[]
 for r in rows[:rank]:
  v=[r[-1]]+[-r[i]for i in freevar]
  den=lcm(*(x.denominator for x in v))
  eq.append((den,[int(x*den)for x in v]))
 for v in product(*(range(1,x+1)for x in bounds)):
  if sum(v)>N-2:continue
  x=[0]*m
  for i,a in zip(freevar,v):x[order[i]]=a
  for i,(den,C) in zip(piv,eq):
   ans=C[0]+sum(a*b for a,b in zip(C[1:],v))
   if ans<=0 or ans%den:break
   x[order[i]]=ans//den
  else:
   if sum(a for a,t in zip(x,types)if t in bounded)>BD:continue
   assert sum(x)==N-2
   PP=tuple(a for a,u in zip(P,x[:len(P)])for _ in range(u))
   QQ=tuple(a for a,u in zip(Q,x[len(P):])for _ in range(u))
   F=(A%5,)+PP+(c,)+QQ
   G=(B%5,)+tuple(add(a,q)for a in QQ)+(add(b,1+q),)+tuple(add(a,1+q)for a in PP)
   H=(b,)+F[1:];H2=(add(c,q),)+G[1:]
   assert not free(F) and not free(G) and free(H) and free(H2)
   assert sum(lift(a,I)for a in F)==N and sum(lift(a,J)for a in G)==N
   f,g=key(F),key(G)
   h=key(H);assert h==key(H2)
   if oriented:
    # Include distinct orientations even if source keys coincide.
    if H!=H2:yield (H,H2,F,G)
   elif f!=g:yield (h,min(f,g),max(f,g))
def main():
 pats=json.load(open('rare_collision_patterns.json'))
 for N in map(int,sys.argv[1:]):
  t=monotonic();pairs={p for pat in pats for p in make(pat,N)}
  print(N,len(pairs),'helper keys',len({p[0]for p in pairs}),'source keys',len({s for p in pairs for s in p[1:]}),'sec',round(monotonic()-t,3),flush=True)
  if N in (7,8,9,10,11,12):assert len(pairs)==dict(zip(range(7,13),(90,139,212,299,419,560)))[N]
if __name__=='__main__':main()
