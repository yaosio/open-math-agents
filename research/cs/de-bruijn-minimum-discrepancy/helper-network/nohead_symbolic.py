"""Parametrize every normalized no-rare-head source from prior
four/five-run structural classification. Retain all nonfree
head replacement failures (a stronger condition than no rare
head). Each tail run support and order fixed; mean is one
equation handled by irreducible bases and balanced pumps."""
from near_symbolic_bases import *
from itertools import product
def nohead(S,A,I):
 T=tuple(x for x,l,P in S);W=(A,)+T
 if I in W and I+3 in W and W.index(I+3)<len(W)-1-W[::-1].index(I):return False
 return not any(free((b,)+tuple(x%5 for x in T))for b in range(5))
def base_runs(A,I,seq):
 C=tuple(a-1 for a in seq);target=1-A-sum(C)
 for z,R in irreducibles(C,target):
  d=len(R);Z=(0,)*d;S=[(a,l+1,tuple(r[i]for r in R))for i,(a,l)in enumerate(zip(seq,z))]
  if nohead(S,A,I):yield canonseg([(A%5,1,Z)]+[(a%5,l,P)for a,l,P in S])
def main():
 Q=set();t=time.monotonic()
 for I in (-1,0):
  vals=range(I,I+4)
  for A in vals:
   for r in (1,2,3):
    for s in product(vals,repeat=r):
     if any(a==b for a,b in zip(s,s[1:])):continue
     Q.update(base_runs(A,I,s))
   for a in range(I,I+3):
    b=a+1
    if 1 not in(a,b):
     for M in(1,2):
      for T in product((a,b),repeat=M):
       if sum(T)==M+1-A and nohead([(x,1,())for x in T],A,I):Q.add(canonseg([(A%5,1,())]+[(x%5,1,())for x in T]))
     continue
    v=a if b==1 else b;count=(1-A)//(v-1)
    if not 0<=count<=2:continue
    # count exceptional symbols, with arbitrary neutral runs in
    # count+1 gaps. Split zero vs positive for fixed support.
    for flags in product((0,1),repeat=count+1):
     d=sum(flags);Z=(0,)*d;S=[];k=0
     for i,f in enumerate(flags):
      if f:
       S.append((1,1,tuple(int(j==k)for j in range(d))));k+=1
      if i<count:S.append((v,1,Z))
     if S and nohead(S,A,I):Q.add(canonseg([(A%5,1,Z)]+[(x%5,l,P)for x,l,P in S]))
 print('all nohead families',len(Q),'dims',Counter(len(s[0][2])for s in Q),'max base N',max(sum(l for a,l,P in s)for s in Q),'sec',round(time.monotonic()-t,3),flush=True)
 json.dump(sorted(Q),open('nohead-symbolic-bases.json','w'),separators=(',',':'))
 # independent expansion via older census.
 from verify_sorted_symbolic import expansions
 for N in (8,12,20,30):
  old=normalized_nohead(N);new={key(w)for s in Q for w in expansions(s,N)}
  assert old==new,(N,len(old),len(new),len(old-new),len(new-old))
  print(N,len(new),'exact independent nohead catalogue',flush=True)
if __name__=='__main__':main()
