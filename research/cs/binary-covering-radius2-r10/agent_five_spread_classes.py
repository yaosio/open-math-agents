#!/usr/bin/env python3
"""Normalize arbitrary five complementary 3-subspaces; generate six cases."""
import itertools,functools,json,pathlib
path=pathlib.Path(__file__).parent
def app(m,x):return functools.reduce(int.__xor__,(m[j] for j in range(3) if x>>j&1),0)
def add(a,b):return tuple(x^y for x,y in zip(a,b))
def mul(a,b):return tuple(app(a,x) for x in b)
def inv(a):return tuple(next(x for x in range(8) if app(a,x)==i) for i in [1,2,4])
I=(1,2,4)
G=[m for m in itertools.product(range(8),repeat=3) if len({app(m,x) for x in range(8)})==8]
S=[a for a in G if add(a,I) in G]
assert len(G)==168 and len(S)==48
A=(2,4,3);Ai=inv(A)
orb=lambda x:{mul(mul(g,x),inv(g)) for g in G}
assert len(orb(A))==len(orb(Ai))==24 and orb(A).isdisjoint(orb(Ai)) and orb(A)|orb(Ai)==set(S)
Bs={b for b in S if add(A,b) in G};C=[g for g in G if mul(g,A)==mul(A,g)]
assert len(Bs)==12 and len(C)==7
Bclasses=[]
while Bs:
 b=min(Bs);o={mul(mul(g,b),inv(g)) for g in C}
 assert o<=Bs; Bs-=o;Bclasses.append((b,len(o)))
def graph(m):return [x|(app(m,x)<<3) for x in range(8)]
cases=[]
for j,(b,size) in enumerate(Bclasses):
 V=[[x for x in range(8)],[x<<3 for x in range(8)],graph(I),graph(A),graph(b)]
 assert all(len(set(v)&set(w))==1 for v,w in itertools.combinations(V,2))
 cases.append({'B':b,'orbitSize':size,'V':V})
print(cases)
json.dump(cases,open(path/'agent-five-spread-classes.json','w'),indent=2)
with open(path/'agent-five-spread-classes.txt','w') as f:
 f.write(str(len(cases))+'\n')
 for c in cases:
  for v in c['V']:f.write(' '.join(map(str,v))+'\n')
