"""Depth-sensitive selection lower bounds from adversarial prefix/suffix projections.

Independent implementation for testing. Ranks k are 1-based. Posets are
tuples of strict successor bitmasks, transitively closed. No claim of
the 16-element optimum. Published static bound: Cremer arXiv:2610.18740
Thm 5/6, published exact antichain lower bounds: Doerrer et al. SEA 2025 Table 3.
"""
from functools import lru_cache
from itertools import combinations
import random,collections,json,time
TABLE={
1:[0],2:[1],3:[2,3],4:[3,4],5:[4,6,6],6:[5,7,8],7:[6,8,10,10],
8:[7,9,11,12],9:[8,11,12,14,14],10:[9,12,14,15,16],
11:[10,13,15,17,18,18],12:[11,14,17,18,19,20],
13:[12,15,18,20,21,22,23],14:[13,16,19,21,23,24,25],
15:[14,17,20,23,24,26,26,27],16:[15,18,21,24,26,27,28,28]}
def bits(m):
 while m:
  l=m&-m;yield l.bit_length()-1;m-=l
@lru_cache(None)
def below(P):
 b=[0]*len(P)
 for i,m in enumerate(P):
  for j in bits(m):b[j]|=1<<i
 return tuple(b)
def add(P,x,y):
 assert not (P[x]>>y&1 or P[y]>>x&1)
 hi=P[y]|1<<y;lo=below(P)[x]|1<<x
 return tuple(m|hi if lo>>i&1 else m for i,m in enumerate(P))
def induced(P,S):
 a=list(bits(S));d={x:i for i,x in enumerate(a)}
 return tuple(sum(1<<d[j] for j in bits(P[x]&S)) for x in a)
def reduce(P,k):
 n=len(P);b=below(P);D=sum(1<<x for x in range(n) if P[x].bit_count()>n-k)
 U=sum(1<<x for x in range(n) if b[x].bit_count()>=k)
 return (P,k) if not (D|U) else (induced(P,((1<<n)-1)&~(D|U)),k-D.bit_count())
def solved(P,k):
 return any(below(P)[x].bit_count()==k-1 and P[x].bit_count()==len(P)-k for x in range(len(P)))
@lru_cache(None)
def static(P,k):
 n=len(P);B=below(P);full=(1<<n)-1;C=fg=fgd=key=0
 for L0 in combinations(range(n),k-1):
  L=sum(1<<x for x in L0)
  if any(B[x]&~L for x in L0):continue
  U=full^L;mins=[x for x in bits(U) if not B[x]&U];maxL=sum(1<<x for x in bits(L) if not P[x]&L)
  b=len(mins)-1;C+=b+1;fg+=1<<b
  for e in mins:
   rest=maxL&~B[e];a=rest.bit_count();key=max(key,a+b)
   if rest>>e==0:fgd+=1<<a
 phi=fg+fgd-C
 return max((phi-1).bit_length(),key)
def matching_cost(P):
 # Disjoint known pairs and isolated keys: every outcome of those
 # pair comparisons gives this exact state up to relabeling.
 B=below(P)
 if any((P[x]|B[x]).bit_count()>1 for x in range(len(P))):return None
 return sum(m.bit_count() for m in P)
@lru_cache(None)
def simple_lower(P,k):
 # Exact empty/matching lower bounds via outcome-independent opening.
 n=len(P);c=matching_cost(P);b=static(P,k)
 if c is not None and n in TABLE:b=max(b,TABLE[n][min(k,n+1-k)-1]-c)
 return b
def projection(P,k,max_remove=3,exact_sub=False):
 n=len(P);full=(1<<n)-1;B=below(P);best=simple_lower(P,k);witness=None
 # Consider downset D and upset U with a nonempty retained middle S.
 for m in range(1,min(max_remove,n-1)+1):
  for removed in combinations(range(n),m):
   mask=sum(1<<x for x in removed);S=full^mask
   for sub in range(1<<m):
    D=sum(1<<x for j,x in enumerate(removed) if sub>>j&1);U=mask^D
    k2=k-D.bit_count()
    if not 1<=k2<=S.bit_count():continue
    if any(B[x]&~D for x in bits(D)):continue
    if any(P[x]&~U for x in bits(U)):continue
    # Forced comparisons involving deleted elements; must occur along
    # every input ordering D < S < U, not just one adversarial input.
    cost=sum(not (P[x]&(D|S)) for x in bits(D))+sum(not (B[x]&(S|U)) for x in bits(U))
    Q=induced(P,S)
    lb=exact(Q,k2) if exact_sub else simple_lower(Q,k2)
    if lb+cost>best:best=lb+cost;witness=(D,U,Q,k2,cost,lb)
 return best,witness
@lru_cache(None)
def exact(P,k):
 Q,j=reduce(P,k)
 if Q!=P or j!=k:return exact(Q,j)
 if solved(P,k):return 0
 n=len(P);B=below(P);v=100
 lb=static(P,k)
 for x in range(n):
  for y in range(x+1,n):
   if (P[x]|B[x])>>y&1:continue
   a=exact(add(P,x,y),k)
   if a+1>=v:continue
   b=exact(add(P,y,x),k)
   v=min(v,max(a,b)+1)
   if v<=lb:return v
 assert v<100
 return v
def test_small():
 rng=random.Random(162657);cnt=collections.Counter();examples=[]
 for n in range(3,8):
  for rep in range(120):
   order=list(range(n));rng.shuffle(order);P=(0,)*n
   for _ in range(rng.randrange(max(1,n//2),n*(n-1)//2+1)):
    x,y=sorted(rng.sample(range(n),2));a,b=order[x],order[y]
    if P[a]>>b&1:continue
    P=add(P,a,b)
   k=rng.randrange(1,n+1)
   P,k=reduce(P,k)
   if len(P)>6 or solved(P,k):continue
   b=static(P,k);s=simple_lower(P,k);m,W=projection(P,k,max_remove=3);e=exact(P,k)
   # exact-subproblem projection is a stronger theoretical lower bound
   m2,W2=projection(P,k,max_remove=3,exact_sub=True)
   assert b<=e and s<=e and m<=e and m2<=e,(P,k,b,s,m,m2,e,W2)
   cnt['cases']+=1;cnt['static exact']+=b==e;cnt['matching exact']+=s==e
   cnt['cheap projection gains']+=m>b;cnt['cheap projection exact']+=m==e
   cnt['exact-sub projection gains']+=m2>b;cnt['exact-sub projection exact']+=m2==e
   if m2>b and len(examples)<10:examples.append({'P':P,'k':k,'static':b,'cheap_projection':m,'exact_projection':m2,'exact':e,'witness':W2})
 print(cnt,'cache',exact.cache_info())
 print(json.dumps(examples))
 return cnt
if __name__=='__main__':test_small()
