"""Small exact audit of local two-tail-coordinate swaps with hidden
mean-restoring head. Ordinary structural proof, not Lean."""
from itertools import product,combinations
from collections import Counter,deque
from functools import lru_cache
def subss(s):return [frozenset(x for i,x in enumerate(s)if m>>i&1)for m in range(1<<len(s))]
def cycle(edges):
 for a,b in edges:
  seen={b}
  while True:
   T=seen|{v for u,v in edges if u in seen}
   if a in T:return True
   if T==seen:break
   seen=T
 return False
@lru_cache(None)
def orders(S):
 pairs=list(combinations(sorted(S),2));out=[]
 for ts in product(range(3),repeat=len(pairs)):
  R=frozenset(e for (a,b),t in zip(pairs,ts)for e in ([(a,b)]if t==0 else [(b,a)]if t==1 else [(a,b),(b,a)]))
  E={((a,0),(a,1))for a in S}
  for a,b in product(S,repeat=2):
   if a!=b:E.add(((a,0),(b,1))if (a,b)in R else ((b,1),(a,0)))
  if not cycle(E):out.append(R)
 return out
def Free(S,R):
 return all(a in S or ((a-1)%5,(a+1)%5)in R for a in range(5))
def prepend(a,S,R):return S|{a},R|{(a,b)for b in S if a!=b}
def mean_feasible(A,S):
 # after each support occurs, further counts nonnegative; only a
 # necessary one-dimensional cone constraint, plus an exact gcd test.
 from math import gcd
 vals=[a-1 for a in S];d=1-A-sum(vals)
 if d>0 and max(vals,default=0)<=0:return False
 if d<0 and min(vals,default=0)>=0:return False
 G=0
 for a in vals:G=gcd(G,a)
 return d==0 if G==0 else d%G==0
@lru_cache(None)
def swap(A,x,y,J,K):
 total=A+x+y;st=x,y;goal=y,x
 Q=deque([st]);seen={st};prev={}
 while Q:
  p,q=Q.popleft()
  if (p,q)==goal:
   path=[(p,q)]
   while path[-1]!=st:path.append(prev[path[-1]])
   return tuple(reversed(path))
  for v in K:
   for u in ((v,q),(p,v)):
    if u not in seen and total-sum(u)in J:
     seen.add(u);prev[u]=(p,q);Q.append(u)
 return None
def main():
 counts=Counter();bad=[];maxsteps=0
 for I in (-1,0):
  V=set(range(I,I+4))
  for A,b in product(V,range(5)):
   if A%5==b:continue
   for S in subss(sorted(v for v in V if v%5!=b)):
    if not S or not mean_feasible(A,S):continue
    rs=frozenset(a%5 for a in S);validR=[]
    for R in orders(rs):
     if (I%5)in rs and ((I+3)%5)in rs and ((I+3)%5,I%5)in R:continue
     # A high at head before a low tail invalid.
     if A==I+3 and I in S:continue
     if Free(*prepend(A%5,rs,R)):continue
     if not Free(*prepend(b,rs,R)):continue
     validR.append(R)
    if not validR:continue
    counts['valid support cases']+=1
    J=frozenset(a for a in V if a%5!=b and not(a==I+3 and I in S))
    base=frozenset(a for a in V if a%5!=b and not((a==I or a==I+3)and a not in S))
    Ks=[base-{I+3},base-{I}] if I in S and I+3 in S else [base]
    fail=[]
    for K in Ks:
     for x,y in combinations(sorted(S&K),2):
      p=swap(A,x,y,J,K)
      if p is None:fail.append((sorted(K),x,y))
      else:maxsteps=max(maxsteps,len(p)-1)
    if fail:
     counts['swap-failure support cases']+=1
     bad.append((I,A,b,sorted(S),sorted(J),fail,len(validR)))
 print(counts,'maxsteps',maxsteps,'failure cases',len(bad))
 for b in bad:print(b)
 assert not bad and maxsteps<=3
if __name__=='__main__':main()
