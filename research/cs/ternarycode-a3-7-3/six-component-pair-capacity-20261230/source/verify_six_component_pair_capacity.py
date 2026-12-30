from itertools import product
from functools import lru_cache
V=list(product(range(3),repeat=4));hd=lambda x,y:sum(a!=b for a,b in zip(x,y))
A=[sum(1<<j for j,y in enumerate(V) if hd(x,y)>=3) for x in V]
B=[sum(1<<j for j,y in enumerate(V) if hd(x,y)>=2) for x in V]
N=(1<<81)-1
S=[[0,13,32,51,71,73],[8,21,43,47,58,63],[11,25,28,39,60,77]]
P=[sum(1<<j for j,w in enumerate(V) if all(s==0 or (s==1 and j not in c) or (s==2 and all(hd(w,V[i])>=2 for i in c)) for s,c in zip(st,S))) for st in product(range(3),repeat=3)]
calls=0
@lru_cache(None)
def solve(p,q,a,b,d):
 global calls;calls+=1
 if p.bit_count()<a or q.bit_count()<b:return False
 if a==b==0:return True
 # Branch on tighter remaining fiber, including/excluding one candidate.
 if not a or (b and q.bit_count()-b<p.bit_count()-a):
  return solve(q,p,b,a,d)
 v=p&-p;i=v.bit_length()-1;p^=v
 if solve(p&A[i],q&(B[i] if d==1 else N^v),a-1,b,d):return True
 return solve(p,q,a,b,d)
n=0
for l in open('../scratch-cache/six-component-pair-capacity.log'):
 if not l.startswith('bad '):continue
 i,j,d,a,b=map(int,l.split()[1:])
 assert not solve(P[i],P[j],a,b,d)
 assert solve(P[i],P[j],a-1,b,d) and solve(P[i],P[j],a,b-1,d)
 n+=1
print('independent pair restrictions',n,'recursive states',calls);assert n==354
