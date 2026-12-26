"""Finite semilinear parametrization of all sorted normalized roots.

For each run pattern and each choice of positive run slots, impose
the exact occurrence lower bounds and the single normalized mean
equation. Neutral columns contribute unit pumps; a plus/minus
pair contributes its primitive balanced two-column pump. Subtract
these pumps greedily from any solution until irreducible.
At least one sign side must then have all coordinates below
max |coefficient|; the mean equation bounds the other side.
Thus a finite base list plus independent nonnegative pumps
covers ALL lengths, with no bounded-N enumeration.
"""
from roots_global import *
from math import gcd
from itertools import product,combinations
def irreducibles(C,b):
 d=len(C);M=max(map(abs,C),default=0)
 pos=[i for i,c in enumerate(C)if c>0];neg=[i for i,c in enumerate(C)if c<0]
 rays=[]
 for i,c in enumerate(C):
  if c==0:rays.append(tuple(int(j==i)for j in range(d)))
 for i in pos:
  for j in neg:
   g=gcd(C[i],-C[j]);rays.append(tuple(-C[j]//g if k==i else C[i]//g if k==j else 0 for k in range(d)))
 B=abs(b)+sum(abs(c)*max(0,M-1)for c in C)
 bounds=[range(1)if c==0 else range(B//abs(c)+1)for c in C]
 # Enumerate a small sign side; solve other side with bounded sum.
 for bounded,other in [(pos,neg),(neg,pos)]:
  for p in product(range(M),repeat=len(bounded)) if M else [()]:
   z=[0]*d
   for i,x in zip(bounded,p):z[i]=x
   target=b-sum(z[i]*C[i]for i in bounded)
   def fill(j,rem):
    if j==len(other):
     if rem==0 and not any(all(x>=y for x,y in zip(z,r))for r in rays):yield tuple(z)
     return
    i=other[j];c=C[i]
    if rem*c<0:return
    for x in range(rem//c+1):
     z[i]=x;yield from fill(j+1,rem-x*c)
    z[i]=0
   if not other:
    if target==0 and not any(all(x>=y for x,y in zip(z,r))for r in rays):yield tuple(z),tuple(rays)
   else:
    for x in fill(0,target):yield x,tuple(rays)
def bases(pat):
 I,A,b,S,U,tok,domains,dim=pat
 slots=[(j,a)for j,D in enumerate(domains)for a in D];m=len(slots);M=Counter(tok)
 for mask in range(1<<m):
  active=[q for i,q in enumerate(slots)if mask>>i&1];S1=Counter(a for j,a in active)
  if any(M[a]+S1[a]==0 for a in S):continue
  L=[max(1,2-M[a])if a not in U and S1[a]==1 else 1 for j,a in active]
  if any(a in U for j,a in active):continue
  if any(a not in U and M[a]+sum(l for l,(j,b0)in zip(L,active)if b0==a)<2 for a in S):continue
  C=tuple(a-1 for j,a in active)
  target=1-A-sum(a-1 for a in tok)-sum(c*l for c,l in zip(C,L))
  seen=set()
  for z,pumps in irreducibles(C,target):
   if z in seen:continue
   seen.add(z);B=[l+x for l,x in zip(L,z)];d=len(pumps);zero=(0,)*d
   segments=[(b,1,zero)];r=0
   for j in range(len(domains)):
    for i,(h,a)in enumerate(active):
     if h==j:segments.append((a%5,B[i],tuple(p[i]for p in pumps)))
    if j<len(tok):segments.append((tok[j]%5,1,zero))
   # entire template normalized, nonfree source and free helper.
   H=tuple(a for a,c,D in segments for _ in range(c));W=word_source(H)
   if W is None:continue
   # Enlarge adjacent equal letters into one run, sum coefficients.
   out=[]
   for a,l,P in segments:
    if out and out[-1][0]==a:
     h,m,Q=out.pop();out.append((a,l+m,tuple(x+y for x,y in zip(P,Q))))
    else:out.append((a,l,P))
   yield tuple(out)
def main():
 t=time.monotonic();P=patterns();Q={q for p in P for q in bases(p)};C=Counter(len(S[0][2])for S in Q)
 print('all-order sorted-root symbolic families',len(Q),'pump histogram',C,'max base N',max(sum(x[1]for x in S)for S in Q),'seconds',round(time.monotonic()-t,3),flush=True)
 json.dump(sorted(Q),open('sorted-symbolic-bases.json','w'),separators=(',',':'))
if __name__=='__main__':main()
