#!/usr/bin/env python3
"""Canonical relabeling of verified 69 codes into the five universal 70 opening types."""
from canonical_star import cases
from itertools import permutations,combinations
from collections import Counter
import glob,os,json
CASES=list(cases());LOOK={(kind,rs):i for i,(kind,rs,_) in enumerate(CASES)}
def elems(v):return [i for i in range(18) if v>>i&1]
def mapseed(bs,x,y,z):
    common=[set(elems(b))-{x,y} for b in bs if b>>x&1 and b>>y&1]
    assert len(common)==5 and len(set.union(*common))==15
    lone=next(iter(set(range(18))-{x,y}-set.union(*common)))
    zrows=[set(elems(b))-{x,z} for b in bs if b>>x&1 and b>>z&1 and not b>>y&1]
    assert len(zrows) in [4,5]
    if z==lone:kind='leftover';groups=common;special=[];zt=15
    else:kind='in-group';special=next(g for g in common if z in g);groups=[g for g in common if g!=special]+[{lone}];zt=0
    # Canonicalize without permuting group identities blindly: choose lex-min sorted row incidence.
    k=5 if kind=='leftover' else 4
    rowlist=[tuple(i for i,g in enumerate(groups) if r&g) for r in zrows]
    assert all(len(r)==3 for r in rowlist)
    best=None;bestp=None
    for p in permutations(range(k)):
        rr=tuple(sorted(tuple(sorted(p[i] if i<k else i for i in s)) for s in rowlist))
        if best is None or rr<best:best=rr;bestp=p
    idx=LOOK[(kind,best)];mp={x:16,y:17,z:zt};p=bestp
    ordered=sorted(zip(rowlist,zrows),key=lambda t:tuple(sorted(p[i] if i<k else i for i in t[0])))
    if kind=='in-group':mp.update(zip(sorted(special-{z}),[1,2]));mp[lone]=15
    avail=[list(range((0 if kind=='leftover' else 3)+3*j,(0 if kind=='leftover' else 3)+3*j+3))for j in range(k)]
    for inds,r in ordered:
        for i in inds:
            a=next(iter(r&groups[i]));
            if i<k:mp[a]=avail[p[i]].pop()
    for i in range(k):
        for a,t in zip(sorted(groups[i]-mp.keys()),sorted(avail[p[i]])):mp[a]=t
    assert len(mp)==18 and len(set(mp.values()))==18
    new=tuple(sorted(sum(1<<mp[i] for i in elems(b)) for b in bs));fixed=CASES[idx][2][1];assert set(fixed)<=set(new)
    return idx,new

def main():
 os.makedirs('star-seeds',exist_ok=True);seen=[set() for _ in CASES];inputs=['published69.txt']+sorted(glob.glob('neutral-seeds/*.txt'))
 for f in inputs:
    bs=[int(x,2) for x in open(f)];HI=[i for i in range(18) if sum(b>>i&1 for b in bs)==20]
    for x in HI:
     nb=[y for y in HI if y!=x and sum((b>>x&1) and (b>>y&1) for b in bs)==5]
     for y,z in permutations(nb,2):
      i,n=mapseed(bs,x,y,z);seen[i].add(n)
    print(f, [len(s) for s in seen],flush=True)
 for i,S in enumerate(seen):
    for j,b in enumerate(sorted(S)[:32]):open(f'star-seeds/{i}-{j:03}.txt','w').write(''.join(format(v,'018b')+'\n' for v in b))
 print('total exact distinct', [len(s) for s in seen],flush=True)
if __name__=='__main__':main()
