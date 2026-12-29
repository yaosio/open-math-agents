"""Exact finite list-color lemmas and the only remaining disconnected 8-word geometry."""
from projected_connected_atlas import *
import numpy as np
S=list(product(range(3),repeat=2));CM=[sum(1<<j for j,v in enumerate(S) if all(a!=b for a,b in zip(u,v))) for u in S];C=[{j for j in range(9) if m>>j&1} for m in CM]
# P3 extension: every pair of endpoint lists >=4 has at most4 bad
# middle cells. All 45 equality cases require identical 4-element lists.
L=[x for x in range(512) if x.bit_count()>=4];worst=0
for a in L:
 for b in L:
  bad=sum(not (x:=a&c) or not (y:=b&c) or (x==y and x.bit_count()==1) for c in CM)
  assert bad<=4
  if bad==4:assert a==b and a.bit_count()==4;worst+=1
print('P3 lists',len(L)**2,'sharp cases',worst,flush=True)
# Four-vertex connected outside color image. Any of P4, star, paw can
# be assigned four distinct suffix cells in the complement of that image.
graphs=[[(0,1),(1,2),(2,3)],[(0,1),(0,2),(0,3)],[(0,1),(0,2),(1,2),(0,3)]]
n=0
for k in range(1,5):
 for U in combinations(range(9),k):
  A=set(U);st=[U[0]];seen=set(st)
  while st:
   x=st.pop();z=(C[x]&A)-seen;seen|=z;st+=list(z)
  if seen!=A:continue
  n+=1;V=set(range(9))-A
  for g in graphs:assert any(all(q[b] in C[q[a]] for a,b in g) for q in permutations(V,4))
print('connected outside images',n,'P4/star/paw all extend',flush=True)
# Only disconnected C4 + C4 remains. Enumerate each second square relative
# to first normalized square in coords0,1, all cross distance >=2.
A={(0,0,0,0,0),(1,0,0,0,0),(0,1,0,0,0),(1,1,0,0,0)};Q={};raw=0;t=time.monotonic()
for i,j in combinations(range(5),2):
 rem=[a for a in range(5) if a not in (i,j)]
 for p in product(range(3),repeat=3):
  for a in combinations(range(3),2):
   for b in combinations(range(3),2):
    B=set()
    for x,y in product(a,b):
     w=[0]*5
     for z,v in zip(rem,p):w[z]=v
     w[i]=x;w[j]=y;B.add(tuple(w))
    if any(sum(a!=b for a,b in zip(u,v))<2 for u,v in product(A,B)):continue
    raw+=1;W=sorted(A|B);key=canon(W);Q[key]=W
print('C4+C4 raw',raw,'canonical',len(Q),flush=True)
bad=[];imposs=0
for key,W in Q.items():
 if not possible(W):
  imposs+=1
  if all(possible(W[:i]+W[i+1:]) for i in range(8)):bad.append(W)
print('disconnected minimal',len(bad),'overall impossible',imposs,'time',time.monotonic()-t,flush=True)
json.dump(bad,open('/tmp/a373-disconnected-atlas8.json','w'),indent=2)
