"""Exact color refinement and witnessed automorphism orbits of the 60-core.
A returned mapping is independently checked against every edge. Failure to
find a mapping after search cap is UNKNOWN, never an orbit exclusion.
Use witnessed maps to avoid testing isomorphic deletion sets."""
import json,pathlib,collections,time
from itertools import combinations
j=json.load(open(pathlib.Path(__file__).resolve().parent.parent/'certificates/source-nearmiss-77.json'))
E={tuple(e) for e in j['edges'] if e[1]<60}
A=[set() for _ in range(60)]
for a,b in E:A[a].add(b);A[b].add(a)

def verify(p):
 return sorted(p)==list(range(60)) and {tuple(sorted((p[a],p[b]))) for a,b in E}==E

def refine(c,d):
 while True:
  sig=[(c[i],tuple(sorted(c[j] for j in A[i]))) for i in range(60)]
  tig=[(d[i],tuple(sorted(d[j] for j in A[i]))) for i in range(60)]
  types={x:i for i,x in enumerate(sorted(set(sig+tig)))}
  a=[types[x] for x in sig];b=[types[x] for x in tig]
  if collections.Counter(a)!=collections.Counter(b):return None
  if len(set(a))==len(set(c)):return a,b
  c,d=a,b

def find(mapping,cap=10000):
    c=[len(A[i]) for i in range(60)];d=c[:]
    for j,(a,b) in enumerate(mapping.items(),10):c[a]=d[b]=j
    nodes=0
    def rec(c,d):
        nonlocal nodes
        nodes+=1
        if nodes>cap:return None
        x=refine(c,d)
        if not x:return None
        c,d=x;C=collections.defaultdict(list);D=collections.defaultdict(list)
        for i,v in enumerate(c):C[v].append(i)
        for i,v in enumerate(d):D[v].append(i)
        if len(C)==60:
            p=[D[v][0] for v in c];assert verify(p);return p
        cls=min((v for v in C if len(C[v])>1),key=lambda v:len(C[v]))
        u=C[cls][0];label=max(c)+1
        for v in D[cls]:
            a=c[:];b=d[:];a[u]=b[v]=label
            p=rec(a,b)
            if p:return p
        return None
    p=rec(c,d)
    if p:assert all(p[u]==v for u,v in mapping.items())
    return p,nodes

def orbits():
    t=time.monotonic();unused=set(range(60));out=[];maps={}
    while unused:
        v=min(unused);orb=[]
        for w in sorted(unused):
            p,n=find({v:w})
            if p:orb.append(w);maps[(v,w)]=p
        assert v in orb
        unused-=set(orb);out.append(orb)
    print('witnessed single vertex orbits',out,'time',time.monotonic()-t)
    # For each representative v, partition remaining vertices under its stabilizer.
    # Unordered dropped pairs can then be covered by pairs (v,w) of these orbit reps.
    pairs=[];pmaps={}
    for orb in out:
        v=orb[0];untested=set(range(60))-{v}
        while untested:
            w=min(untested);part=[]
            for x in sorted(untested):
                p,n=find({v:v,w:x})
                if p:part.append(x);pmaps[(v,w,x)]=p
            assert w in part
            untested-=set(part)
            pairs.append((v,w))
    # Merge unordered duplicate orbit representatives by witnessed swaps.
    keep=[];pairmaps=[]
    for a,b in pairs:
        covered=False
        for c,d in keep:
            for x,y in [(a,b),(b,a)]:
                p,_=find({c:x,d:y})
                if p:pairmaps.append(((c,d),(a,b),p));covered=True;break
            if covered:break
        if not covered:keep.append((a,b))
    print('witnessed unordered pair representatives',len(keep),keep,'time',time.monotonic()-t)
    return out,keep,maps,pmaps,pairmaps
if __name__=='__main__':
    o,p,m,s,t=orbits()
    json.dump({'orbits':o,'pair_reps':p,'vertex_maps':[[list(k),v] for k,v in m.items()],
      'stabilizer_maps':[[list(k),v] for k,v in s.items()],'pair_merges':t},
      open(pathlib.Path(__file__).resolve().parent.parent/'certificates/core-autowitnesses.json','w'))
