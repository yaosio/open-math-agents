"""Exact compact global and H7/8 conditional cuts for full-fiber partition.
Uses published mixed (2 binary,4 ternary,d3) cap22 and complete size22
catalogue corner profile (6,6,5,5). Missing-ball22 independently verified.
"""
import itertools as I,json,sys
from cnf_counter import CNF
d=json.load(open(sys.argv[1]));a=json.load(open(sys.argv[2]));C=CNF(a['nv'])
occ={(tuple(T),tuple(y)):u for T,y,u in d['occ']}
W=list(I.product(range(3),repeat=7));X={w:i+1 for i,w in enumerate(W)}
# Four cells in any binary face: triple-six-plus-four would total at
# least22; exact22 profiles never have three sixes. Larger impossible.
for T in I.combinations(range(7),3):
 for j in range(3):
  other=[k for k in range(3) if k!=j]
  for fixed in range(3):
   for exclude in I.product(range(3),repeat=2):
    G=[occ[T,y] for y in I.product(range(3),repeat=3) if y[j]==fixed and all(y[k]!=e for k,e in zip(other,exclude))]
    assert len(G)==4
    for i in range(4):C.add(*[-u[3] if k==i else -u[5] for k,u in enumerate(G)])
print('global binary face catalogue cuts',len(C.C)-1,flush=True)
P=list(I.product(range(3),repeat=4));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
for sel,H,T,anchor,words in a['reps']:
 if H<7:continue
 assert tuple(T)==(0,1,2)
 for j in T:
  C.add(-sel,-occ[(j,),(0,)][34 if H==8 else 37]) # cap34/37
 for exclude in I.product((1,2),repeat=3):
  G=[occ[tuple(T),y] for y in I.product(range(3),repeat=3) if all(x!=e for x,e in zip(y,exclude))]
  cap=36 if H==8 else 37
  while len(G)>1:
   G.sort(key=len);G=[C.merge_unary(G[0],G[1],cap+1)]+G[2:]
  C.add(-sel,-G[0][cap])
 if H!=8:continue
 Q=[tuple(w[3:]) for w in words];m=[z for z in P if z not in Q and all(D(z,w)>=3 for w in Q)]
 assert len(m)==1;m=m[0];Q.append(m)
 assert all(D(x,y)==3 for x,y in I.combinations(Q,2))
 balls=[{z for z in P if D(z,x)<=1} for x in Q]
 assert set.union(*balls)==set(P) and sum(map(len,balls))==81
 ball=set(z for z in P if D(z,m)<=1)
 G=[[X[w] for w in W if sum(bool(x) for x in w[:3])==j and w[3:] in ball] for j in (1,2,3)]
 C.add(-sel,-C.count(sum(G,[]),23))
 for U in ((6,12,4),(6,11,5)):C.add(-sel,*[-C.count(g,t) for g,t in zip(G,U)])
 # If one or more tail-center words selected, every prefix neighbor in
 # this ball is excluded; at most21 selected in total.
 center=[X[w] for w in W if any(w[:3]) and w[3:]==m]
 cap21=C.count(sum(G,[]),22)
 for x in center:C.add(-sel,-x,-cap21)
 print('H8 omitted perfect tail center',m,'ball sizes',list(map(len,G)),flush=True)
C.dump(sys.argv[3]);json.dump(dict(nv=C.n,nc=len(C.C)),open(sys.argv[3]+'.meta','w'))
print('catalog delta',C.n-a['nv'],len(C.C),flush=True)
