import json
from itertools import permutations,combinations
CODES=json.load(open('astra-S7-even-codes.json'))
allrep=[]
for ci,d in enumerate(CODES):
 C=set(d['C']);G=[]
 for p in permutations(range(7)):
  m=tuple(sum((x>>i&1)<<p[i]for i in range(7))for x in range(128))
  if {m[x]for x in C}==C:G.append(m)
 reps=[(0,0,0),(0,0,1)]
 S=set(C)-{0}
 while S:
  x=min(S);orb={m[x]for m in G};S-=orb
  reps.extend([(x,0,k)for k in (0,1,2)])
 # rank2 map image plane, image of negative point determines type (0 or one of 3)
 planes={tuple(sorted((x,y,x^y)))for x,y in combinations(sorted(C-{0}),2)}
 cases={(p,v)for p in planes for v in (0,*p)}
 while cases:
  p,v=min(cases);orb={(tuple(sorted(m[x]for x in p)),m[v])for m in G}
  cases-=orb
  x,y=p[:2];z=0 if v==0 else (1 if v==x else 2 if v==y else 3)
  reps.append((x,y,z))
 print(ci,len(C),len(G),len(reps))
 allrep.append(reps)
json.dump(allrep,open('astra-S7-map-orbits.json','w'))
