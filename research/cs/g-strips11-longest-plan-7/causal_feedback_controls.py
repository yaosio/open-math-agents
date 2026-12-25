"""Independent explicit shortest-path literal occurrence counts versus
feedback constraints for random functional and multi-parent graphs."""
from causal_feedback_bounds import constraints,bound
from collections import deque
import random
rng=random.Random(551);paths=0;usedall=0;checks=0
for z in range(150):
 A=[]
 for e in range(14):
  p=rng.choice([p for p in range(14)if p!=e]);A.append((p,e))
  if z%3==0 and rng.randrange(3)==0:A.append((rng.choice([p for p in range(14)if p!=e]),e))
 A=set(A);C=constraints(A,7,2)
 for _ in range(3):
  s=rng.randrange(128);D={s:0};par={};Q=deque([s])
  while Q:
   u=Q.popleft()
   for p,e in A:
    if (u>>(p//2)&1)!=p%2:continue
    v=(u&~(1<<(e//2)))|((e%2)<<(e//2))
    if v not in D:D[v]=D[u]+1;par[v]=(u,e);Q.append(v)
  for t in rng.sample(list(D),min(8,len(D))):
   v=t;seq=[]
   while v!=s:v,e=par[v];seq.append(e)
   seq=seq[::-1][:51];u=s
   for e in seq:u=(u&~(1<<(e//2)))|((e%2)<<(e//2))
   T=sum(1<<(2*i+(u>>i&1))for i in range(7));c=[seq.count(p)for p in range(14)]
   for p in range(14):
    for F,M in C[p]:
     assert c[p]<=sum(c[q]for q in F)+(M&T).bit_count(),(A,s,t,p,F,M,c)
     checks+=1
   assert bound(C,T,max(23,max(c)))>=len(seq)
   paths+=1;usedall+=len(set(p//2 for p in seq))==7
print(paths,'independent shortest paths,',usedall,'all 7 variables,',checks,'feedback inequalities verified')
