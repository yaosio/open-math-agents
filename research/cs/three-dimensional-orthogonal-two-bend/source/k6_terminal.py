"""Look for a K6 gadget with all free +z ports on z=constant, distinct x,
three nonplane U matching edges below plane, planar octahedron above.
A checked gadget would realize arbitrary x-matched external edges."""
from lazy_full_sat import FullSAT,neg
from itertools import combinations
import json,time
es=list(combinations(range(6),2));S=FullSAT(6,es,canonical=True,compact=True,symmetry=False)
M={(0,1),(2,3),(4,5)}
for v in range(6):
    S.add([S.eq(S.vertex[0][2],S.vertex[v][2])])
    for w in range(v):S.add([neg(S.eq(S.vertex[v][0],S.vertex[w][0]))])
for e,(u,v) in enumerate(es):
    for s in S.shapes:
        if (u,v) in M:
            if s!=(2,0,2):S.add([neg(S.choices[e,s])])
        else:
            if 2 in s:S.add([neg(S.choices[e,s])])
    if (u,v) in M:
        S.add([S.portvar[e,u,2,-1]]);S.add([S.portvar[e,v,2,-1]])
t=time.monotonic()
ans,d=S.solve(3000,20000)
print(ans,dict(S.stats),time.monotonic()-t,flush=True)
if d:
    pos,edges,R=d
    data={'pos':pos,'routes':R}
    print(json.dumps(data))
    open('/tmp/k6-terminal-drawing.json','w').write(json.dumps(data))
