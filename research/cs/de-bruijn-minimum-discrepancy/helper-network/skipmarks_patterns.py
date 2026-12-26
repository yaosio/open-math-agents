"""Root catalogue for sorting the entire unmarked subsequence.
The marks split a globally sorted string, so variable runs <=
(number nonunique symbols)+(number marks), regardless of their positions."""
from sorted_root_patterns import valid_cases
from swap_audit import subss
from itertools import combinations_with_replacement,permutations
from collections import Counter
def patterns():
 out=set();stats=Counter();maxdim=0;maxvars=0
 for I,A,b,S in valid_cases():
  S=set(S);rs={x%5:x for x in S};missing=set(range(5))-set(rs)-{b}
  W=[c for c in missing if (c-1)%5!=b];assert len(W)<=1
  if W:
   c=W[0];p=rs[(c-1)%5];q=rs[(c+1)%5]
  for U in subss(sorted(S)):
   marks=sorted(set(U)|({p,q}if W else set()));V=sorted(S-set(U))
   for order in permutations(marks):
    if W and order.index(p)>order.index(q):continue
    if I in order and I+3 in order and order.index(I)>order.index(I+3):continue
    # Each cut chooses the shared value at that boundary. A cut
    # between different values is represented by setting a run
    # on one side to zero. All other cuts remain globally ordered.
    for cuts in combinations_with_replacement(range(len(V)),len(order))if V else [()]:
     if V:
      boundaries=(0,)+cuts+(len(V)-1,)
      Ds=[V[a:b+1]for a,b in zip(boundaries,boundaries[1:])]
     else:Ds=[[]for _ in range(len(order)+1)]
     slots=[x for D in Ds for x in D]
     both=any(x<1 for x in slots)and any(x>1 for x in slots)
     ub=slots if both else [x for x in slots if x==1]
     rank=0 if not ub else 1 if len(set(ub))==1 else 2
     dim=len(ub)-rank
     stats[dim]+=1;maxdim=max(maxdim,dim);maxvars=max(maxvars,len(slots))
     out.add((I,A,b,tuple(sorted(S)),tuple(sorted(U)),tuple(order),tuple(tuple(D)for D in Ds),dim))
 print('skipmarks patterns',len(out),'hist',sorted(stats.items()),'max slots',maxvars,'max free dim',maxdim,flush=True)
 return sorted(out,key=str)
if __name__=='__main__':patterns()
