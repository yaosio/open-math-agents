"""Exact univariate all-order rare-reservation audit.

A template is (symbol, base length, slope), meaning a repeated
symbol of length base+slope*t, t>=0. All lengths positive at t=0.
A candidate rare head is the last position of one of the segments:
any earlier position leaves its duplicate in the unshifted suffix.
For t>=1 every nonzero affine segment is positive. Each possible
cut, translation and hidden source head is checked symbolically.
No samples or large-N extrapolation are used in the audit.
"""
from attach_exceptions import free, word_source, phases
from collections import Counter
def nonzero(a,b,positive):return a+b>0 if positive else a>0
def val(a,b,t):return a+b*t
def compressed(seg,t,positive):
 return tuple(x%5 for x,a,b in seg if nonzero(a,b,positive))
def actual(seg,t):return tuple(x%5 for x,a,b in seg for _ in range(val(a,b,t)))
def sum_affine(seg):return tuple(sum((x%5)*(a,b)[j] for x,a,b in seg)for j in (0,1))
def len_affine(seg):return tuple(sum((a,b)[j]for x,a,b in seg)for j in (0,1))
def audit(seg):
 assert all(0<=x<5 and a>=1 and b>=0 for x,a,b in seg)
 N0,N1=len_affine(seg);S0,S1=sum_affine(seg)
 assert free(compressed(seg,0,False))
 # t=0 exactly: all positive-size blocks are known.
 w=actual(seg,0);g=(sum(w)-len(w))%5
 for r,u in enumerate(phases(w)):
  if u[0] in u[1:]:continue
  for q in range(5):
   v=tuple((a+q)%5 for a in u)
   if word_source(v) is not None and (sum(v)-len(v))%5!=g:return False,('t=0',r,q)
 # t>=1; rare start must be the last letter of a segment.
 r0=r1=0
 for i,(x,a,b) in enumerate(seg):
  r0+=a;r1+=b;cut0,cut1=r0-1,r1
  tail=list(seg[i+1:])+[((y+1)%5,c,d)for y,c,d in seg[:i]]+[((x+1)%5,a-1,b)]
  tail=[(y,c,d)for y,c,d in tail if c+d>0]
  if any(y==x for y,c,d in tail):continue
  raw=(x,)+tuple(y for y,c,d in tail)
  if not free(raw):continue
  for q in range(5):
   h=(x+q)%5
   for I in (-1,0):
    lift={y%5:y for y in range(I,I+4)}
    if any((y+q)%5 not in lift for y,c,d in tail):continue
    T=[(lift[(y+q)%5],c,d)for y,c,d in tail]
    a0=N0-sum(y*c for y,c,d in T);a1=N1-sum(y*d for y,c,d in T)
    # Gap difference is cut index + translation * length mod 5.
    D0=cut0+q*N0;D1=cut1+q*N1
    for A in range(I,I+4):
     if A%5==h:continue
     W=(A,)+tuple(y for y,c,d in T)
     if I in W and I+3 in W and W.index(I+3)<len(W)-1-W[::-1].index(I):continue
     if free(tuple(y%5 for y in W)):continue
     if a1:
      z=A-a0
      if z%a1:continue
      t=z//a1
      if t>=1 and (D0+D1*t)%5:return False,('point',t,i,q,I,A)
     elif a0==A and (D0%5 or D1%5):return False,('family',i,q,I,A,D0%5,D1%5)
 return True,None
def plan_audit(words,index):
 """Pump one position of each word by t copies of its fixed symbol.
 Every path contact is preserved if that position never changes.
 This only checks private reservations, not collisions between
 distinct unreserved orbit assignments or nonflexible core overlaps."""
 assert len({w[index]for w in words})==1
 assert all(sum(a!=b for a,b in zip(u,v))==1 for u,v in zip(words,words[1:]))
 for i,w in enumerate(words):
  ok,why=audit([(a,1,int(j==index)) for j,a in enumerate(w)])
  if not ok:return False,(i,why)
 return True,None
def test():
 from random import Random
 R=Random(9234);C=Counter()
 for _ in range(5000):
  # random free base words and random affine segments
  seg=[(R.randrange(5),R.randrange(1,3),R.randrange(2))for _ in range(R.randrange(4,11))]
  if not free(actual(seg,0)):continue
  ok,why=audit(seg);C['accepted' if ok else 'rejected']+=1
  # independently exercise points; acceptance must never overlook one.
  for t in range(1,12):
   if not ok:break
   w=actual(seg,t);g=(sum(w)-len(w))%5
   assert free(w)
   for u in phases(w):
    if u[0] in u[1:]:continue
    for q in range(5):
     v=tuple((a+q)%5 for a in u)
     if word_source(v)is not None:assert (sum(v)-len(v))%5==g,(seg,t,u,q)
  if not ok and why[0] in ('t=0','point'):
   t=why[1] if why[0]=='point' else 0
   w=actual(seg,t);g=(sum(w)-len(w))%5
   assert any(word_source(v)is not None and (sum(v)-len(v))%5!=g
    for u in phases(w)if u[0]not in u[1:]for q in range(5)for v in [tuple((a+q)%5 for a in u)])
 print(C,flush=True)
if __name__=='__main__':test()
