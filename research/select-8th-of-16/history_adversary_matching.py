"""Try a structural refutation with outcome-independent survivor matching only.
The original lost-history experiment without this guard is UNSOUND: a
fixed arbitrary surviving history cannot be subtracted from an
antichain lower bound. This guarded variant requires disjoint pairs.

Try a very small structural refutation using only 14/15-key
median/rank lower bounds and lost-history comparisons. No numeric oracle.
Budget-limited exploration reports UNKNOWN rather than a counterexample
to the actual selection problem."""
import time,sys,collections
from projection_bound import below,bits,add,solved
from disk_oracle import colors,iso
N=16;K=8;BUD=28;FULL=(1<<N)-1
def match_survives(E,B,D,U):
 S=FULL^(D|U)
 return all(((E[i]|B[i])&S).bit_count()<=1 for i in bits(S))
def raw_base(P,E,t):
 B=below(P);EB=below(E)
 lo=[x for x in range(N)if not B[x]]
 hi=[x for x in range(N)if not P[x]]
 # One extreme, exact projection removes every comparison incident
 # to it; charge only when it has no prior relation to the retained keys.
 for x in hi:
  if EB[x].bit_count()+int(not B[x])>=2 and match_survives(E,EB,0,1<<x):return True
 for x in lo:
  if E[x].bit_count()+int(not P[x])>=3 and match_survives(E,EB,1<<x,0):return True
 # Two high extremes (upset of size2), or one each: rank is median of14.
 for x in hi:
  for y in range(N):
   if y==x:continue
   if P[y]&~(1<<x):continue
   U=(1<<x)|(1<<y);D=0
   lost=sum((E[i].bit_count() if U>>i&1 else (E[i]&U).bit_count())for i in range(N))
   c=sum(not(B[i]) for i in (x,y))
   if lost+c>=4 and match_survives(E,EB,D,U):return True
  for y in lo:
   if y==x:continue
   D=1<<y;U=1<<x;S=FULL^(D|U)
   lost=sum(E[i].bit_count()if (D|U)>>i&1 else (E[i]&(D|U)).bit_count() for i in range(N))
   c=int(not(P[y]&S))+int(not(B[x]&S))
   if lost+c>=4 and match_survives(E,EB,D,U):return True
 return False
# All graphs we explore are raw comparison DAGs with no redundant query;
# closure P may be recovered from E. Exact graph isomorphism memo.
memo={};cnt=collections.Counter();t0=time.monotonic();maxnodes=int(sys.argv[1])if len(sys.argv)>1 else 200000
def go(P,E,d):
 if raw_base(P,E,d):cnt['base']+=1;return True
 if solved(P,K) or d==0:cnt['unclosed']+=1;return False
 co,sig=colors(E);key=(d,sig)
 for Q,v in memo.get(key,[]):
  if iso(E,Q):cnt['hit']+=1;return v
 cnt['visit']+=1
 if cnt['visit']>maxnodes:raise TimeoutError
 B=below(P);EB=below(E);seen=set();moves=[]
 for i in range(N):
  for j in range(i+1,N):
   if (P[i]|B[i])>>j&1:continue
   ci=(E[i],EB[i]);cj=(E[j],EB[j]);c=tuple(sorted([ci,cj]))
   if c in seen:continue
   seen.add(c)
   # Hardest for this adversary first: touching neither maximum nor
   # a saturated minimum avoids the immediate single-extreme bounds.
   score=int(not P[i] and B[i]!=0)+int(not P[j] and B[j]!=0)+int(not B[i]and E[i].bit_count()>=2)+int(not B[j]and E[j].bit_count()>=2)
   moves.append((score,i,j))
 for _,i,j in sorted(moves):
  a=list(E);a[i]|=1<<j;ea=tuple(a)
  a=list(E);a[j]|=1<<i;eb=tuple(a)
  pa=add(P,i,j);pb=add(P,j,i)
  if raw_base(pa,ea,d-1) or raw_base(pb,eb,d-1):continue
  if not go(pa,ea,d-1) and not go(pb,eb,d-1):
   memo.setdefault(key,[]).append((E,False));return False
 memo.setdefault(key,[]).append((E,True));return True
for d in range(8,17):
 try:r=go((0,)*N,(0,)*N,d)
 except TimeoutError:print('BUDGET',d,cnt,'sec',time.monotonic()-t0,flush=True);break
 print('depth',d,'refuted by simple rule',r,cnt,'sec',time.monotonic()-t0,flush=True)
 if r:break
