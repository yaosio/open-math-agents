"""Independent finite certificate for a robust PURE-3-DIR convex-cluster obstruction."""
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
import json
from convex_signs import robust_trap_pack
S=[(0,-4,-8,4),(0,3,4,12),(0,5,2,9),(0,12,-4,10),
   (1,-5,-1,4),(1,2,-13,-5),(1,3,-8,15),(1,15,-6,6),
   (2,-9,-2,12),(2,4,-10,2),(2,10,1,5),(2,13,-11,14)]
E=[]
for u,v in combinations(range(12),2):
    a,b,l,r=S[u];c,d,L,R=S[v]
    if a!=c:
        x=F(d-b,a-c)
        if l<=x<=r and L<=x<=R:E.append((u,v))
expected=[(0,4),(0,5),(0,6),(0,8),(0,9),(1,8),(2,6),(2,8),(3,6),(3,7),(3,10),(3,11),(4,8),(5,11),(6,8),(6,9),(7,10),(7,11)]
assert E==expected
S_E=set(E)
adj=[[] for _ in range(12)]
for a,b in E:adj[a].append(b);adj[b].append(a)
rng=Random(1994)
def faces(adj):
    loc=[{v:i for i,v in enumerate(a)} for a in adj]
    seen=set();f=[]
    for u in range(len(adj)):
        for v in adj[u]:
            if (u,v) in seen:continue
            a,b=u,v;c=[]
            while (a,b) not in seen:
                seen.add((a,b));c.append(a);a,b=b,adj[b][(loc[b][a]-1)%len(adj[b])]
            assert (a,b)==(u,v);f.append(c)
    assert len(seen)==2*len(E)
    return f
for _ in range(100000):
    f=faces(adj)
    if len(f)==2+len(E)-len(adj):break
    for a in adj:rng.shuffle(a)
else:raise RuntimeError('No planar certificate')
assert len(f)==8
print('PURE3 segment intersection exact edges:',E)
print('planar rotation certificate:',adj)
print('Euler faces:',f)
W=[]
def s(a,b,v,pos):
    if v in (a,b):return 0
    return 1 if (pos[v]-pos[a])%12<(pos[b]-pos[a])%12 else -1
for sg in product((0,1),repeat=3):
    O=[]
    for i,rev in enumerate(sg):
        a=list(range(4*i,4*i+4));O.extend(a[::-1] if rev else a)
    pos={v:i for i,v in enumerate(O)}
    witnesses,_=robust_trap_pack(O,E);assert witnesses
    x,y=next((x,y) for x,y in witnesses if x//4!=y//4)
    # For every hull gap between successive gadget vertices, either a present hull
    # edge itself separates the chord from outside, or a present chord separates
    # the nonedge's entire open segment from that missing gap.
    cert=[]
    for u,v in zip(O,O[1:]+O[:1]):
        if tuple(sorted((u,v))) in S_E:
            cert.append((u,v,'edge'));continue
        sep=[]
        for a,b in E:
            sx,sy=s(a,b,x,pos),s(a,b,y,pos);su,sv=s(a,b,u,pos),s(a,b,v,pos)
            if sx*sy<0 or su*sv<0:continue
            if (sx or sy)*(su or sv)==-1:sep.append((a,b))
        assert sep,(sg,x,y,u,v)
        cert.append((u,v,list(sep[0])))
    # choose one gadget edge spanning same pair of direction classes for separating
    sep=next((u,v) for u,v in E if {u//4,v//4}=={x//4,y//4})
    W.append({'reversals':sg,'order':O,'nonedge':[x,y],'pair_edge':sep,'gap_certificate':cert})
    print('flips',sg,'trapped nonedge',(x,y),'inter-copy separator edge type',sep)
out={'segments':S,'edges':E,'rotation':adj,'faces':f,'witnesses':W}
open('research/math/planar-obstacle-number/source/convex_cluster_certificate.json','w').write(json.dumps(out,indent=2)+'\n')
