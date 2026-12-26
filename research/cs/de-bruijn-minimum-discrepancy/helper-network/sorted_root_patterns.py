"""Finite catalogue for endpoints of the marked sorting algorithm.
Degree of the root family bounds free positive run-length variables
after exact length and mean equations."""
from swap_audit import subss,orders,Free,prepend,mean_feasible
from itertools import product,permutations
from collections import Counter
import json
def valid_cases():
 for I in (-1,0):
  V=set(range(I,I+4))
  for A,b in product(V,range(5)):
   if A%5==b:continue
   for S in subss(sorted(v for v in V if v%5!=b)):
    if not S or not mean_feasible(A,S):continue
    rs=frozenset(a%5 for a in S)
    for R in orders(rs):
     if I%5 in rs and (I+3)%5 in rs and ((I+3)%5,I%5)in R:continue
     if A==I+3 and I in S:continue
     if Free(*prepend(A%5,rs,R)):continue
     if Free(*prepend(b,rs,R)):
      yield I,A,b,S;break
def patterns():
 out=set();stats=Counter();maxdim=0;maxvars=0
 for I,A,b,S in valid_cases():
  S=set(S);rs={x%5:x for x in S};missing=set(range(5))-set(rs)-{b}
  # At most one missing-letter witness whose predecessor is not head.
  W=[c for c in missing if (c-1)%5!=b]
  assert len(W)<=1
  if W:
   c=W[0];p=rs[(c-1)%5];q=rs[(c+1)%5]
  else:p=q=None
  for U in subss(sorted(S)):
   marks=sorted(set(U)|({p,q}if W else set()))
   assert None not in marks # distinct marked symbols; witness first/last
   for order in permutations(marks):
    if W and order.index(p)>order.index(q):continue
    # Cut in any gap between marked letters (possibly empty).
    split=I in S and I+3 in S
    boundary_options=range(len(order)+1) if split else [None]
    coincident=None
    # Align the extreme cut with a marked extreme when possible.
    # last low is known if unique or the marked last witness q;
    # first high is known if unique or the marked first witness p.
    if split:
     if I in U or (W and I==q):
      boundary_options=[order.index(I)+1];coincident='after-low'
     elif I+3 in U or (W and I+3==p):
      boundary_options=[order.index(I+3)];coincident='before-high' 
    for cut in boundary_options:
     # Cut is an extra separator (not a letter). Relative position of
     # low/high marks must respect the cut.
     tok=list(order)
     if split:
      if I in marks and order.index(I)>=cut:continue
      if I+3 in marks and order.index(I+3)<cut:continue
      tok.insert(cut,'|')
     # Gap just after all tokens to its left.
     domains=[]
     for j in range(len(tok)+1):
      D=S-set(U)
      if split:
       if '|' not in tok[:j]:D=D-{I+3}
       else:D=D-{I}
      if W:
       if p not in tok[:j]:D=D-{p} # before first predecessor
       if q in tok[:j]:D=D-{q} # after last successor
      if coincident is not None and j==tok.index('|')+int(coincident=='before-high'):
       D=set()
      domains.append(sorted(D))
     # Choosing all available symbols maximizes number of run slots.
     m=sum(map(len,domains));vset={x for D in domains for x in D}
     # Removing run types cannot increase nullity: m-rank is
     # dimension of a kernel, and deletion restricts it.
     rank=0 if m==0 else 1 if len(vset)==1 else 2
     dim=m-rank
     maxdim=max(maxdim,dim);maxvars=max(maxvars,m);stats[dim]+=1
     out.add((I,A,b,tuple(sorted(S)),tuple(sorted(U)),tuple(tok),tuple(tuple(D)for D in domains),dim))
 print('maximal-domain patterns',len(out),'nullity histogram',sorted(stats.items()),'max run slots',maxvars,'max free dimension',maxdim)
 for P in sorted(out,key=str):
  if P[-1]==maxdim:print('maximal example',P);break
 return sorted(out,key=str)
if __name__=='__main__':
 P=patterns();json.dump(P,open('sorted_root_patterns.json','w'))
