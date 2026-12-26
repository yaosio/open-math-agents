"""Tighter root catalogue after global adjacent inversion sorting:
the extreme order is preserved locally without splitting a block."""
from sorted_root_patterns import valid_cases
from swap_audit import subss,swap
from itertools import combinations,permutations
from collections import Counter
import json
def audit():
 bad=[];n=0;steps=0
 for I,A,b,S in valid_cases():
  V=set(range(I,I+4))
  J=frozenset(x for x in V if x%5!=b and not(x==I+3 and I in S))
  for y,x in combinations(sorted(S),2):
   if y==I and x==I+3:continue # forbidden extreme inversion
   K=frozenset(a for a in V if a%5!=b and not((a==I or a==I+3)and a not in (x,y)))
   p=swap(A,x,y,J,K);n+=1
   if p is None:bad.append((I,A,b,S,x,y))
   else:steps=max(steps,len(p)-1)
 print('global inversion cases',n,'failures',len(bad),'max steps',steps,flush=True)
 assert not bad and steps<=3
def patterns():
 out=set();stats=Counter();maxdim=0;maxvars=0
 for I,A,b,S in valid_cases():
  S=set(S);rs={x%5:x for x in S};missing=set(range(5))-set(rs)-{b}
  W=[c for c in missing if (c-1)%5!=b];assert len(W)<=1
  if W:
   c=W[0];p=rs[(c-1)%5];q=rs[(c+1)%5]
  else:p=q=None
  for U in subss(sorted(S)):
   marks=sorted(set(U)|({p,q}if W else set()))
   for order in permutations(marks):
    if W and order.index(p)>order.index(q):continue
    split=I in S and I+3 in S
    for cut in range(2*len(order)+1)if split else [None]:
     # Alternating blocks (even indices) and marks (odd).
     if split and any((x==I and 2*j+1>cut)or(x==I+3 and 2*j+1<cut)for j,x in enumerate(order)):continue
     domains=[]
     for j in range(len(order)+1):
      D=S-set(U)
      if split:
       if 2*j<cut:D=D-{I+3}
       elif 2*j>cut:D=D-{I}
      if W:
       if p not in order[:j]:D=D-{p}
       if q in order[:j]:D=D-{q}
      domains.append(sorted(D))
     slots=[x for D in domains for x in D]
     # All slots either unbounded if both signs exist, or only
     # the value one is unbounded; bounded counts are controlled
     # by the fixed mark/head contribution to the mean equation.
     both=any(x<1 for x in slots)and any(x>1 for x in slots)
     unbounded=slots if both else [x for x in slots if x==1]
     r=0 if not unbounded else 1 if len(set(unbounded))==1 else 2
     dim=len(unbounded)-r
     maxdim=max(maxdim,dim);maxvars=max(maxvars,len(slots));stats[dim]+=1
     out.add((I,A,b,tuple(sorted(S)),tuple(sorted(U)),tuple(order),tuple(tuple(D)for D in domains),dim))
 print('global sorted patterns',len(out),'dimension histogram',sorted(stats.items()),'max slots',maxvars,'max free dim',maxdim,flush=True)
 for P in sorted(out,key=str):
  if P[-1]==maxdim:print('maximal example',P);break
 return sorted(out,key=str)
if __name__=='__main__':audit();P=patterns();json.dump(P,open('global_sorted_patterns.json','w'))
