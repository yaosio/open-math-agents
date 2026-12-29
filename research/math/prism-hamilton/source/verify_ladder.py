"""Standalone direct checker: no dependency on search code or graph packages."""
import json,itertools,pathlib

def edges(L):
    n=2*L;layers=[]
    base=[]
    base.extend((i,L+i) for i in range(L))
    base.extend((i,i+1) for i in range(L-1))
    base.extend((i+L,i+L+1) for i in range(L-1))
    for a in [0,n]:layers.extend((x+a,y+a) for x,y in base)
    layers.extend((i,i+n) for i in range(n))
    for z in [0,1]:
        for i,v in enumerate([0,L,L-1,n-1]):layers.append((v+z*n,2*n+4*z+i))
    return layers,2*n

def signature(L,bits):
    E,k=edges(L)
    if not (0<=bits<1<<len(E)):return None
    results=[]
    for c in [1,0]:
        par=list(range(k+8));deg=[0]*(k+8)
        def root(a):
            while par[a]!=a:a=par[a]
            return a
        for i,(u,v) in enumerate(E):
            if ((bits>>i)&1)==c:
                deg[u]+=1;deg[v]+=1
                a,b=root(u),root(v)
                if a==b:return None # cycle
                par[a]=b
        if deg[:k]!=[2]*k:return None
        D={}
        for i in range(k,k+8):
            if deg[i]:D.setdefault(root(i),[]).append(i-k)
        if set(D)!={root(i) for i in range(k)}:return None
        if any(len(p)!=2 for p in D.values()):return None
        results.append(tuple(sorted(tuple(p) for p in D.values())))
    return tuple(results)

P=pathlib.Path(__file__).resolve().parents[1]/'notes/ladder-certificate.json'
cert=json.loads(P.read_text())
short={s for b in range(1<<len(edges(1)[0])) if (s:=signature(1,b)) is not None}
matched=set()
for row in cert:
    a=signature(1,row['short']);b=signature(3,row['long'])
    assert a is not None and a==b and a not in matched,row
    matched.add(a)
assert short==matched,(len(short),len(matched))
print(f'PASS: all {len(short)} base signatures (from {1<<len(edges(1)[0])} colorings), each exact matching replacement verified')

# Smaller certificate: validate one witness pair per orbit; independently expand the boundary actions.
small=json.loads((P.parent/'ladder-orbit-certificate.json').read_text());covered=set()
for row in small:
    s=signature(1,row['short']);t=signature(3,row['long']);assert s==t and s is not None
    orbit=set()
    for x in range(8):
        parts=tuple(tuple(sorted(tuple(sorted((i^x,j^x))) for i,j in part)) for part in s)
        orbit.add(parts);orbit.add(parts[::-1])
    assert len(orbit)==row['orbit'] and not (covered&orbit)
    covered |= orbit
assert covered==short
print(f'PASS: {len(small)} disjoint symmetry-orbit witnesses cover all {len(short)} signatures')
