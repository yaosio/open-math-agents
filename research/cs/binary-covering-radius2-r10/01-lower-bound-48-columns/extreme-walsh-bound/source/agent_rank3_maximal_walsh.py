from itertools import product
W = [[(-1)**((x&y).bit_count()) for y in range(8)] for x in range(8)]
def transform(v):
    return [sum(a*b for a,b in zip(row,v)) for row in W]
profiles=set()
for s in product([-16,16],repeat=7):
    n=transform((48,)+s)
    if min(n)<0:continue
    assert all(t%8==0 for t in n)
    n=[t//8 for t in n]
    profiles.add(tuple(sorted(n,reverse=True)))
    if 16 in n:
        p=[i for i in range(8) if n[i]==8]
        assert len(p)==4 and p[0]^p[1]^p[2]^p[3]==0
        assert n.index(16) not in p
assert profiles=={(16,8,8,8,8,0,0,0),(20,4,4,4,4,4,4,4)}
patterns=set()
for w in (0,4,8,12):
    for s in product([-1,1],repeat=8):
        f=[w*t for t in transform(s)]
        if any(t%16 for t in f):continue
        f=[t//8 for t in f]
        if max(map(abs,f[1:]))>4:continue
        patterns.add((sum(abs(t)==2 for t in f[1:]),
                      sum(abs(t)==4 for t in f[1:]),abs(f[0])))
assert patterns=={(0,0,b) for b in (0,4,8,12)}|{(0,1,0),(0,3,4),(0,4,0),(3,0,2),(4,0,0),(7,0,6)}
print(sorted(profiles))
print(sorted(patterns))
