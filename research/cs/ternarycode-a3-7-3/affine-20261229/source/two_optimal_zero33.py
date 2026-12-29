"""Enumerate two disjoint unique optimal zero-sum6 33-codes (Brouwer et al. Lemma5.2iii), normalize first and quotient second by its stabilizer.
A compatible unrestricted third slice of 34 words would construct a 100-word ternary length7 d3 code.
"""
from itertools import product,permutations,combinations
W=[w for w in product(range(3),repeat=6) if sum(w)%3==0];ix={w:i for i,w in enumerate(W)};N=len(W);C={(a,)*6 for a in range(3)}
for a,b,c in permutations(range(3)):
 p=(a,b,c,c,b)
 for j in range(5):C.add((a,)+p[j:]+p[:j])
d=lambda a,b:sum(x!=y for x,y in zip(a,b));assert len(C)==33 and all(sum(x)%3==0 for x in C) and min(d(a,b) for a,b in combinations(C,2))>=3
I=tuple(sorted(ix[x] for x in C));S0=set(I);S=set();G=[]
# Scan every coordinate permutation, but find stabilizing translations by requiring image of zero in C.
for p in permutations(range(6)):
 K=[tuple(w[i] for i in p) for w in W];J=[K[i] for i in I]
 for t in C:
  if {ix[tuple((a+b)%3 for a,b in zip(w,t))] for w in J}==S0:
   G.append([ix[tuple((a+b)%3 for a,b in zip(w,t))] for w in K])
P={tuple(sorted(tuple(w[i] for i in p) for w in C)) for p in permutations(range(6))}
for A in P:
 for t in W:
  S.add(tuple(sorted(ix[tuple((a+b)%3 for a,b in zip(w,t))] for w in A)))
assert len(S)==486 and len(G)==360
Q={t for t in S if S0.isdisjoint(t)};assert len(Q)==150;R=[];sizes=[]
while Q:
 t=min(Q);o={tuple(sorted(g[i] for i in t)) for g in G};assert o<=Q;Q-=o;R.append(t);sizes.append(len(o))
print('all size33 codes',len(S),'fixed pair second choices150','stabilizer',len(G),'representatives',len(R),'orbit sizes',sizes,flush=True)
with open('/tmp/a373-twozero33.txt','w') as f:
 f.write(' '.join(''.join(map(str,W[i])) for i in I)+'\n');f.writelines(' '.join(''.join(map(str,W[i])) for i in t)+'\n' for t in R)
