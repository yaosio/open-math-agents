from lazy_full_sat import FullSAT,neg
from itertools import combinations
import json,time
es=list(combinations(range(6),2));S=FullSAT(6,es,canonical=True,compact=True,symmetry=False)
X=[0,1];Y=[2,3,4,5];M={(0,1):(2,0,2),(2,3):(2,1,2),(4,5):(2,1,2)}
for v in range(6):S.add([S.eq(S.vertex[0][2],S.vertex[v][2])])
for u,v in combinations(X,2):S.add([neg(S.eq(S.vertex[u][0],S.vertex[v][0]))])
for u,v in combinations(Y,2):S.add([neg(S.eq(S.vertex[u][1],S.vertex[v][1]))])
for u in X:
 for v in Y:
  S.add([S.lt(S.vertex[u][0],S.vertex[v][0])]);S.add([S.lt(S.vertex[v][1],S.vertex[u][1])])
for e,(u,v) in enumerate(es):
 for s in S.shapes:
  if (u,v) in M:
   if s!=M[u,v]:S.add([neg(S.choices[e,s])])
  else:
   if 2 in s:S.add([neg(S.choices[e,s])])
 if (u,v) in M:S.add([S.portvar[e,u,2,-1]]);S.add([S.portvar[e,v,2,-1]])
t=time.monotonic();ans,d=S.solve(3000,20000);print(ans,dict(S.stats),time.monotonic()-t,flush=True)
if d:
 pos,edges,R=d;data={'pos':pos,'routes':R};print(json.dumps(data));open('/tmp/k6-terminal-mixed.json','w').write(json.dumps(data))
