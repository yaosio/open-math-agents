from itertools import product,permutations
from functools import lru_cache
V=list(product(range(3),repeat=4));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=3) for x in V];B=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=2) for x in V]
F=(1<<81)-1;S=[sum(1<<i for i in q) for q in [[0,13,32,51,71,73],[8,21,43,47,58,63],[11,25,28,39,60,77]]]
def bits(s):
 while s:b=s&-s;s-=b;yield b.bit_length()-1
def en(P,k,S=0):
 if not k:yield S;return
 while P.bit_count()>=k:
  b=P&-P;P^=b;i=b.bit_length()-1;yield from en(P&A[i],k-1,S|b)
def adj(s):
 p=F
 for i in bits(s):p&=B[i]
 return p
I={v:i for i,v in enumerate(V)};Q=set()
for T in en(A[0],8,1):
 for v in V:Q.add(sum(1<<I[tuple((a+b)%3 for a,b in zip(V[i],v))] for i in bits(T)))
assert len(Q)==72
@lru_cache(None)
def has(P,k):
 if not k:return True
 while P.bit_count()>=k:
  b=P&-P;P^=b;i=b.bit_length()-1
  if has(P&A[i],k-1):return True
 return False
T={}
for state in product(range(3),repeat=3):
 p=F
 for s,S0 in zip(state,S):
  if s==1:p&=~S0
  elif s==2:p&=adj(S0)
 cap=max((p&q).bit_count() for q in Q)
 if cap<7:cap=next(k for k in range(min(6,p.bit_count()),-1,-1) if has(p,k))
 T[state]=cap;print('state',*state,'pool',p.bit_count(),'cap',cap)
for a in T:
 assert all(T[b]==T[a] for b in permutations(a))
print('invariant under color permutations')
R=(1<<15)|(1<<49)|(1<<56)
for i,j,k in permutations(range(3)):
 assert adj(S[i])&adj(S[j])==S[k]|R
 assert adj(S[i])&adj(S[j])&~S[k]==R
assert all(D(V[i],V[j])==4 for i,j in __import__('itertools').combinations(bits(R),2))
for i,j,k in permutations(range(3)):
 Q=adj(S[i])&~(S[j]|S[k]);cliques=list(en(Q,5))
 assert len(cliques)==6
 assert all(a&b for a,b in __import__('itertools').combinations(cliques,2))
print('shared three-tail pool and pairwise intersection of all six maximal five-cliques verified')
