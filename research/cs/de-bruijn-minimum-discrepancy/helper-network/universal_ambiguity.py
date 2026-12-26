"""Prove an entire parametric root family has conflicting private
reservations. Checking just the base word is insufficient: the two
normalized hidden-head equations and rare-cut supports must hold at
every parameter value, and their gap difference must never be zero.
Such a family is excluded from the private-root obligation by definition.
"""
from affine_containment import cv
from affine_orbit_conflict import gap,signature
from symbolic_attach_sorted import expand_base,source_forall
from symbolic_pump_multi import audit
from exception_canonical_symbolic import coalesce
from verify_force_to_private import same
from collections import Counter
import json,time,sys

def other(S):
 S=coalesce(S);w,P=expand_base(S);assert source_forall(w,P)
 d=len(S[0][2]);Z=(0,)*d;N=sum(l for a,l,P in S);NN=tuple(sum(P[j]for a,l,P in S)for j in range(d));r=0;R=Z
 for i,(a,l,P)in enumerate(S):
  r+=l;R=tuple(x+y for x,y in zip(R,P));cut=r-1
  if any(x==a for x,l,P in S[i+1:])or any(x==(a-1)%5 for x,l,P in S[:i]):continue
  T=[(a,1,Z)]+list(S[i+1:])+[((x+1)%5,l,P)for x,l,P in S[:i]]
  if l>1:T.append(((a+1)%5,l-1,P))
  elif any(P):continue
  for q in range(5):
   if (cut+q*N)%5==0 or any((x+q*y)%5 for x,y in zip(R,NN)):continue
   V=tuple(((x+q)%5,l,P)for x,l,P in T);v,Q=expand_base(V)
   if source_forall(v,Q):
    assert same(S,V)and gap(S)!=gap(V)
    return V
 return None

def main(n):
 S={cv(s)for s in json.load(open(f'root-halo-retry-unresolved-{n}.json'))};A=[];U=[];t=time.monotonic()
 for s in sorted(S):
  v=other(s)
  if v:A.append([s,v])
  else:U.append(s)
 print(n,'universal ambiguity',len(A),'remaining',len(U),'sec',round(time.monotonic()-t,3),flush=True)
 json.dump(A,open(f'root-universal-ambiguity-{n}.json','w'),separators=(',',':'));json.dump(U,open(f'root-real-unresolved-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':main(int(sys.argv[1]))
