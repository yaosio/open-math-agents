#!/usr/bin/env python3
"""Walk only among verified 69-word codes via neutral connected trades.
Find higher diversity without permitting invalid intermediate codes. On each code, enumerate
all exchanges removing up to two old words; this is exact at that neighborhood radius.
"""
import itertools,random,time,collections,os
import numpy as np
N=18
ALL=np.array([sum(1<<i for i in s) for s in itertools.combinations(range(N),5)],dtype=np.int32)
POPC=np.array([i.bit_count() for i in range(1<<N)],dtype=np.int8)

def neighbors(B):
    b=np.array(B,dtype=np.int32); conflicts=POPC[ALL[:,None]&b[None,:]]>=3
    k=conflicts.sum(axis=1); by=collections.defaultdict(list)
    for i in np.flatnonzero(k<=2):
        a=int(ALL[i]);
        if a in B:continue
        c=tuple(np.flatnonzero(conflicts[i]))
        by[c].append(a)
    for a in by.get((),[]):yield tuple(sorted(B+(a,)))
    for r in [1,2]:
        for rem in itertools.combinations(range(len(B)),r):
            cand=[v for j in range(r+1) for s in itertools.combinations(rem,j) for v in by.get(s,())]
            if len(cand)<r:continue
            for t in itertools.combinations(cand,r+1):
                if all((x&y).bit_count()<=2 for x,y in itertools.combinations(t,2)):
                    yield tuple(sorted([u for i,u in enumerate(B) if i not in rem]+list(t)))
            for t in itertools.combinations(cand,r):
                if all((x&y).bit_count()<=2 for x,y in itertools.combinations(t,2)):
                    yield tuple(sorted([u for i,u in enumerate(B) if i not in rem]+list(t)))

def sig(B):
    # invariant for priority only (not exact isomorphism rejection)
    degrees=[sum((x>>i)&1 for x in B) for i in range(N)]
    return tuple(sorted(degrees))

def main():
    t0=time.monotonic();b=tuple(sorted(int(x,2) for x in open('published69.txt')));seen={b};queue=[b];hist=collections.Counter();rng=random.Random(20261224);n=0
    os.makedirs('neutral-seeds',exist_ok=True)
    while queue and time.monotonic()-t0<90:
        # Favor firm degree balance, with random ties. 350 incidences requires deficit<=10.
        if rng.random()<.7:queue.sort(key=sig);B=queue.pop()
        else:B=queue.pop(rng.randrange(len(queue)))
        n+=1;hist[sig(B)]+=1
        if hist[sig(B)]==1 or n%10==0:open(f'neutral-seeds/seed-{n:04}.txt','w').write(''.join(format(v,'018b')+'\n' for v in B))
        for c in neighbors(B):
            assert len(set(c))==len(c) and all((x&y).bit_count()<=2 for x,y in itertools.combinations(c,2))
            if len(c)>=70:open('neutral-candidate.txt','w').write(''.join(format(v,'018b')+'\n' for v in c));print('FOUND',len(c),flush=True);return
            if c not in seen:seen.add(c);queue.append(c)
        if n%25==0:print('expanded',n,'distinct',len(seen),'queue',len(queue),'degree signatures',len(hist),flush=True)
    print('done',n,'distinct',len(seen),'queued',len(queue),'degree signatures',len(hist),'seconds',time.monotonic()-t0,flush=True)
if __name__=='__main__':main()
