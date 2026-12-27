import json,itertools
for d in [3,5]:
    name=f'a50-t11-rank9-zero-col{d}-hists'+('-replay' if d==3 else '')+'.txt'
    H={tuple(map(int,l.split())) for l in open(name)}
    records=json.load(open(f'a50-t11-rank9-zero-coloop{d}-orbits.json'))
    def walsh(h):
        return [sum(a*(-1)**((x&i).bit_count()%2) for i,a in enumerate(h)) for x in range(1<<d)]
    P=list(itertools.permutations(range(d)))
    maps=[[sum(((i>>j)&1)<<p[j] for j in range(d)) for i in range(1<<d)] for p in P]
    seen=set()
    for h,w in records:
        assert walsh(h)==w
        orb={tuple(h[i] for i in m) for m in maps}
        assert orb<=H and not seen&orb
        seen|=orb
    assert seen==H
    print(d,len(H),len(records),'PASS')
