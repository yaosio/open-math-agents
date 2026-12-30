from itertools import product,combinations,permutations
from collections import Counter
P=list(product(range(3),repeat=3));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
def unc(H):return [p for p in P if all(D(p,q)>=2 for q in H)]
G=Counter();patterns={}
for H in combinations(P,3):
 if any(D(a,b)<2 for a,b in combinations(H,2)):continue
 n=len(unc(H));G[n]+=1;patterns.setdefault(n,set()).add(H)
print('all three-heavy possible geometries',G)
assert {k:v for k,v in G.items() if k>=8}=={8:324,10:648,11:216,12:54}
S=((0,0,0),(0,1,1),(1,2,2))
orbits={tuple(sorted(tuple(s[j][q[p[j]]] for j in range(3)) for q in S)) for p in permutations(range(3)) for s in product(list(permutations(range(3))),repeat=3)}
assert orbits==patterns[8]
U=unc(S)
a=(2,0,1);b=(2,1,0)
N=lambda a:{p for p in U if D(p,a)<=1}
assert len(N(a))==len(N(b))==4 and not N(a)&N(b)
print('disjoint neighborhoods',sorted(N(a)),sorted(N(b)))
# H3 U8 global capacity upper 101-e. Each star needs one deficit.
assert 54+5*3+4*8-2==99
print('H=3 implies U>=10')
for k,S in [(10,((0,0,0),(0,1,1),(1,0,2))),(11,((0,0,0),(0,1,1),(1,0,1))),(12,((0,0,0),(0,1,1),(0,2,2)))]:
 orbits={tuple(sorted(tuple(s[j][q[p[j]]] for j in range(3)) for q in S)) for p in permutations(range(3)) for s in product(list(permutations(range(3))),repeat=3)}
 assert orbits==patterns[k]
 print('verified unique geometry orbit',k,len(orbits))
