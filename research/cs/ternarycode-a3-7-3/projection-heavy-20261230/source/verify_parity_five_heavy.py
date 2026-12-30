"""Exact elimination of FIVE heavy fibers in a ternary parity plane.
Uses verified perfect9/adjacent-six facts, literal masks, no SAT."""
from itertools import product,combinations,permutations
from functools import lru_cache
from collections import Counter
V=list(product(range(3),repeat=4));P3=list(product(range(3),repeat=3));I={v:i for i,v in enumerate(V)}
hd=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=[sum(1<<j for j,y in enumerate(V) if hd(x,y)>=3) for x in V]
B=[sum(1<<j for j,y in enumerate(V) if hd(x,y)>=2) for x in V]
ALL=(1<<81)-1
def bits(m):
 while m:
  q=m&-m;m^=q;yield q.bit_length()-1
@lru_cache(None)
def cliques(P,k):
 if k==0:return (0,)
 if P.bit_count()<k:return ()
 out=[]
 while P.bit_count()>=k:
  b=P&-P;P^=b;i=b.bit_length()-1
  out.extend(b|q for q in cliques(P&A[i],k-1))
 return tuple(out)
@lru_cache(None)
def cavity(S):
 q=ALL
 for i in bits(S):q&=B[i]
 return q
@lru_cache(None)
def exists(P,k):
 if k==0:return True
 while P.bit_count()>=k:
  b=P&-P;P^=b;i=b.bit_length()-1
  if exists(P&A[i],k-1):return True
 return False
@lru_cache(None)
def mx(P):
 for k in range(min(6,P.bit_count()),0,-1):
  if exists(P,k):return k
 return 0
def choose(P,lo,hi):
 for k in range(min(hi,mx(P)),max(1,lo)-1,-1):
  yield from ((k,q) for q in cliques(P,k))
rep=sum(1<<i for i in [0,13,32,51,71,73]);assert rep.bit_count()==6
all6={1|m for m in cliques(A[0],5)}
good={m for m in all6 if mx(cavity(m))>=5}
orb=set()
for p in permutations(range(4)):
 for s in product((1,2),repeat=4):
  for anchor in bits(rep):
   t=V[anchor];m=sum(1<<I[tuple(s[j]*(V[x][p[j]]-t[p[j]])%3 for j in range(4))] for x in bits(rep));orb.add(m)
assert len(all6)==928 and len(good)==96 and orb==good
plane=[v for v in P3 if sum(v)%3==0];outside=[v for v in P3 if sum(v)%3!=0]
prefixes=[(0,0,2),(1,1,2),(0,1,2),(1,0,2),(0,0,0),(1,1,1)]
x,y,a,b,c,d=prefixes;low=set(prefixes[2:]);heavy=[v for v in plane if v not in low];other=[v for v in outside if v not in (x,y)]
allowed={frozenset(L) for L in combinations(plane,4) if sum(all(hd(v,u)!=1 for u in plane if u not in L) for v in outside)==2}
shape_orb=set()
for p in permutations(range(3)):
 for s in (1,2):
  for t in plane:
   shape_orb.add(frozenset(tuple((s*v[p[j]]+t[j])%3 for j in range(3)) for v in low))
assert len(allowed)==27 and shape_orb==allowed
# explicit automorphisms used for canonical x/y and a/b choices
def swap_ab(v):return (v[1],v[0],v[2])
def swap_xy(v):return tuple((1-z)%3 for z in swap_ab(v))
assert [swap_ab(v) for v in prefixes]==[x,y,b,a,c,d]
assert [swap_xy(v) for v in prefixes]==[y,x,a,b,d,c]
nbr=[[i for i,h in enumerate(heavy) if hd(v,h)==1] for v in other];assert all(nbr)
inc=list(e for e in product(range(3),repeat=5) if sum(e)<=3)
# Max residual count cap per fifteen/sixteen outside cells after fixed local cluster.
@lru_cache(None)
def cap2(P):
 if not P:return 0
 return 2 if any(P&A[i] for i in bits(P)) else 1
def caps(S):
 R=[]
 for v in other:
  q=ALL
  for z,m in zip(prefixes,S):
   d0=hd(v,z)
   if d0==1:q&=cavity(m)
   elif d0==2:q&=~m
  R.append(q)
 return R
def upper(S):
 total=sum(m.bit_count() for m in S);R=caps(S);cc=[cap2(q) for q in R]
 possible=[e for e in inc if total+35+sum(e)+sum(min(v,2-max(e[i] for i in J)) for v,J in zip(cc,nbr))>=100]
 return possible,R
def validate(S):
 assert all(m.bit_count()<=6 for m in S) and sum(m.bit_count() for m in S)>=33
 assert all(all(A[i]>>j&1 for i,j in combinations(list(bits(m)),2)) for m in S)
 for i,j in combinations(range(6),2):
  dist=hd(prefixes[i],prefixes[j])
  if dist==1:assert not S[j]&~cavity(S[i])
  elif dist==2:assert not S[i]&S[j]
cnt=Counter();surv=[];X=rep;P=cavity(X);H={k:cliques(P,k) for k in range(3,7)}
for na in range(3,7):
 for nb in range(na,7):
  if na+nb<9:continue
  for A0 in H[na]:
   for B0 in H[nb]:
    if A0&B0 or (na==nb and B0<A0):continue
    Q=P&~(A0|B0);cm=mx(Q);need=27-na-nb-cm
    if need>12:continue
    Y=cavity(A0|B0)&~X
    for ny in range(max(3,need-6),7):
     for Y0 in cliques(Y,ny):
      DP=cavity(Y0)&~(A0|B0);dm=mx(DP)
      if 6+na+nb+cm+ny+dm<33:continue
      for nc in range(max(3,27-na-nb-ny-dm),cm+1):
       for C0 in cliques(Q,nc):
        for nd in range(max(3,27-na-nb-ny-nc),dm+1):
         for D1 in cliques(DP,nd):
          S=(X,Y0,A0,B0,C0,D1);validate(S);cnt[sum(m.bit_count() for m in S)]+=1
          e,R=upper(S)
          if e:surv.append((S,e,R))
print('x6 cluster counts',dict(cnt),'survivors',len(surv),flush=True)
assert cnt=={33:1286,34:24} and len(surv)==24
for S,e,R in surv:
 assert e==[(0,0,0,0,0)] and sum(m.bit_count() for m in S)==33
 assert all(cap2(q)==2 for q in R)
 u,v=other.index((0,0,1)),other.index((0,2,2));assert hd(other[u],other[v])==2
 assert all(a&b for a in cliques(R[u],2) for b in cliques(R[v],2))
print('24 x6 survivors: forced conflicting pairs, all excluded',flush=True)
cnt=Counter();surv=[];A0=rep;P=cavity(A0)
for nx,X in choose(P,5,5):
 for ny,Y0 in choose(P&~X,4,5):
  if nx==ny and Y0<X:continue
  Q=cavity(X|Y0)&~A0
  for nb,B0 in choose(Q,5,6):
   Cpool=cavity(X)&~(A0|B0);Dpool=cavity(Y0)&~(A0|B0)
   for nc,C0 in choose(Cpool,max(5,33-6-nx-ny-nb-mx(Dpool)),6):
    for nd,D1 in choose(Dpool,max(5,33-6-nx-ny-nb-nc),6):
     S=(X,Y0,A0,B0,C0,D1);validate(S);cnt[sum(m.bit_count() for m in S)]+=1
     e,R=upper(S)
     if e:surv.append((S,e,R))
print('both centers<6 cluster counts',dict(cnt),'survivors',len(surv),flush=True)
assert cnt=={33:996,34:12} and not surv
print('EXACT: no 5-heavy parity plane in any size100 code')
