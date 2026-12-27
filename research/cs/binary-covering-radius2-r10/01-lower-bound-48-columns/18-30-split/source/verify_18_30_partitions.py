"""Exact integer replay for two 18/30 centroid partitions (no |W|16)."""
def partitions(n,maxpart,p=()):
    if n==0:
        yield p
    else:
        for x in range(min(n,maxpart),1-1,-1):
            yield from partitions(n-x,x,p+(x,))
# Same zero XOR: e support spans affine dimension9, so >=10; parent used >=9.
assert [p for p in partitions(28,8) if len(p)>=9 and sum(x*x for x in p)==168]==[(8,7,7,1,1,1,1,1,1)]
# Same nonzero XOR: f support affine spans8; weighted affine evaluation is
# doubly even, rank9. Restriction to odd multiplicities is self-orthogonal.
out=[]
for p in partitions(28,12):
    t=len(p)
    if t<9 or sum(p[:8])>24:continue
    ss=sum(x*x for x in p);o=sum(x%2 for x in p)
    if not 160<=ss<=232 or ss%8 or o>2*(t-9):continue
    out.append((p,(ss-160)//8,o))
assert set(out)=={((12,2,2,2,2)+(1,)*8,1,8),((12,)+(1,)*16,0,16)}
for p,m,o in out:print(p,'m',m,'odd support',o)
out=[]
for p in partitions(28,14):
    t=len(p);ss=sum(x*x for x in p);o=sum(x%2 for x in p)
    if t<8 or sum(p[:7])>24 or o>2*(t-8) or 0<o<16:continue
    if 144<=ss<=360 and ss%8==0:out.append(p)
assert set(out)=={(13,)+(1,)*15,(12,)+(1,)*16,(11,3)+(1,)*14,(12,)+(2,)*8,(10,4)+(2,)*7}
print('dimension2: five exact partitions replayed')
