"""Derive sorted 17-wire networks by fixing input constants in larger published networks.
All candidates are checked by independent zero-one replay; no claimed lower bound."""
import re, pathlib, itertools, collections, json
records=json.loads(pathlib.Path('data/baselines/larger-networks-18-20.json').read_text())
root=pathlib.Path('data/projected')
root.mkdir(exist_ok=True)
out={};stats=[]
def project(n,gates,fixed):
    active=iter(range(17));m=[fixed[i] if i in fixed else next(active) for i in range(n)]
    # -1 constant zero, -2 constant one. Each live label maps to current wire.
    g=[]
    for i,j in gates:
        a,b=m[i],m[j]
        if a>=0 and b>=0:
            g.append(tuple(sorted((a,b))))
            if a>b:m[i],m[j]=b,a
        elif a==-2 or b==-1:
            m[i],m[j]=b,a
    assert [a for a in m if a>=0]==list(range(17)),(n,m)
    return tuple(g)
def canon(g):
    # Disjoint comparisons commute; greedily choose smallest ready comparator.
    import heapq
    last=[-1]*17;succ=[[] for _ in g];ind=[0]*len(g)
    for i,(a,b) in enumerate(g):
        for j in set((last[a],last[b]))-{-1}:succ[j].append(i);ind[i]+=1
        last[a]=last[b]=i
    q=[(c,i) for i,c in enumerate(g) if not ind[i]];heapq.heapify(q);r=[]
    while q:
        c,i=heapq.heappop(q);r.append(c)
        for j in succ[i]:
            ind[j]-=1
            if not ind[j]:heapq.heappush(q,(g[j],j))
    return tuple(r)
for record in records:
        n=record["wires"];name=record["name"];g=record["gates"]
        size=int(re.search(r'L(\d+)D',name)[1]);assert len(g)==size,(name,len(g))
        hist=collections.Counter()
        for inds in itertools.combinations(range(n),n-17):
            for vals in itertools.product((-1,-2),repeat=n-17):
                p=project(n,g,dict(zip(inds,vals)));hist[len(p)]+=1
                if len(p)<=72:out.setdefault(canon(p),{'network':name,'fixed':list(zip(inds,vals))})
        stats.append((name,dict(sorted(hist.items()))))
print('histograms',json.dumps(stats),'unique size<=72',len(out))
for i,(p,meta) in enumerate(sorted(out.items(),key=lambda x:(len(x[0]),x[0]))):
    name=f'projected-{len(p)}-{i:03d}'
    (root/(name+'.txt')).write_text(''.join(f'{a} {b}\n' for a,b in p))
    (root/(name+'.json')).write_text(json.dumps(dict(meta,source='https://bertdobbelaere.github.io/sorting_networks_extended.html'),indent=2))
print('unique size histogram',dict(collections.Counter(map(len,out))))
