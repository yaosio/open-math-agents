"""All-parameter sufficient verifier for the canonical sparse-U
color policy. Gap of U orientation must be compatible with every
private reservation and globally maximal under the canonical
(score, minimum-gap) tie-break. Proving maximality before
filtering by private reservations is conservative and sound.
"""
from canonical_U import U,score,free
from symbolic_pump_multi import audit as reserve_audit,dot,add,mul,sumcol
from symbolic_attach_sorted import expand_base
from itertools import product
from functools import lru_cache
def shift_flags(S,flags):
 idx=[j for j,f in enumerate(flags)if f]
 return [(a,l+dot(P,flags),tuple(P[j]for j in idx))for a,l,P in S]
def full(S):return tuple(a for a,l,P in S for _ in range(l))
def gap_coeff(S):
 d=len(S[0][2]);return sum((a-1)*l for a,l,P in S),tuple(sum((a-1)*P[j]for a,l,P in S)for j in range(d))
def U_rotations(S):
 # Cut only at a first occurrence (segment boundary). No
 # a in prefix and no a+1 in suffix iff transformed 4 absent.
 seen=set();r=0;d=len(S[0][2]);R=(0,)*d
 N=sum(l for a,l,P in S);NN=tuple(sum(P[j]for a,l,P in S)for j in range(d))
 for i,(a,l,P)in enumerate(S):
  if a not in seen:
   seen.add(a);q=(3-a)%5
   if not any(x==(a+1)%5 for x,l,P in S[i:]):
    V=tuple(((x+q)%5,m,Q)for x,m,Q in S[i:])+tuple(((x+q+1)%5,m,Q)for x,m,Q in S[:i])
    if U(full(V)):yield V,r+q*N,tuple(x+q*y for x,y in zip(R,NN))
  r+=l;R=tuple(x+y for x,y in zip(R,P))
def min_gap(g,G,h,H):
 # For all independent nonnegative parameter values, current
 # gap <= competitor modulo5. All residues are reachable.
 if not any(x%5 for x in G+H):return g%5<=h%5
 return all((g+dot(G,r))%5<=(h+dot(H,r))%5 for r in product(range(5),repeat=len(G)))
def always_reserved(S):
 d=len(S[0][2]);zero=(0,)*d;N=sum(l for a,l,P in S);NN=sumcol((P for a,l,P in S),zero)
 for i,(x,a,B)in enumerate(S):
  tail=list(S[i+1:])+[((y+1)%5,c,C)for y,c,C in S[:i]]+[((x+1)%5,a-1,B)]
  tail=[(y,c,C)for y,c,C in tail if c]
  if any(y==x for y,c,C in tail):continue
  for q in range(5):
   h=(x+q)%5
   for I in (-1,0):
    L={y%5:y for y in range(I,I+4)}
    if any((y+q)%5 not in L for y,c,C in tail):continue
    T=[(L[(y+q)%5],c,C)for y,c,C in tail]
    A=N-sum(y*c for y,c,C in T)
    Ac=add(NN,mul(sumcol((mul(C,y)for y,c,C in T),zero),-1))
    if any(Ac)or not I<=A<=I+3 or A%5==h:continue
    W=(A,)+tuple(y for y,c,C in T)
    if I in W and I+3 in W and W.index(I+3)<len(W)-1-W[::-1].index(I):continue
    if free(tuple(y%5 for y in W)):continue
    return True
 return False
@lru_cache(maxsize=250000)
def canon_ok(S):
 d=len(S[0][2])
 if S[0][0]!=3 or sum(l for a,l,P in S)<9:return False
 if S[0][1]!=1 or any(S[0][2]):return False # preserve single head position
 for flags in product((0,1),repeat=d):
  V=shift_flags(S,flags);w=full(V)
  if not U(w):return False
  if always_reserved(V):continue
  s=score(w);g,G=gap_coeff(V)
  for H,k,K in U_rotations(V):
   t=score(full(H))
   if t>s:return False
   if t==s and not min_gap(g,G,g+k,tuple(x+y for x,y in zip(G,K))):return False
 # Full private-color compatibility, not just U-to-U.
 return reserve_audit(S)[0]
def align(S):
 """Return U orientations of S with identical prescribed gap
 at every parameter value, which are canonical under policy."""
 for V,g,G in U_rotations(S):
  if g%5 or any(x%5 for x in G):continue
  # Expand into unchanging coordinate positions for path search.
  w,P=expand_base(V);H=tuple((a,1,p)for a,p in zip(w,P))
  if canon_ok(H):yield H
def test():
 from random import Random
 from collections import Counter
 from attach_exceptions import phases
 from canonical_U import Canon
 R=Random(481);C=Counter()
 for trial in range(2000):
  n=R.randrange(9,15)
  w=(3,)+tuple(R.randrange(4)for _ in range(n-1));d=R.randrange(1,3)
  P=[(0,)*d]+[tuple(5*R.randrange(2)for _ in range(d))for _ in range(n-1)]
  S=tuple((a,1,p)for a,p in zip(w,P))
  if not U(w):continue
  if not canon_ok(S):C['rejected']+=1;continue
  C['certified']+=1
  for t in product(range(3),repeat=d):
   v=tuple(a for a,l,p in S for _ in range(l+dot(p,t)))
   c=Canon(len(v));assert c.allowed(v) is not None,(S,t,v)
 print(C,flush=True)
if __name__=='__main__':test()
