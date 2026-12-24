#!/usr/bin/env python3
"""Canonicalize exact central-link completions under explicit automorphisms of the fixed star.
All relabelings are checked as permutations preserving the fixed star; equivalence is exact.
"""
from canonical_star import cases,X,Y
import itertools,json,time,collections

def automorphisms(kind,z,fixed):
    # x,y,z fixed; partition other points by their membership in both saturated pair links.
    L=sorted(b for b in fixed if b&Y);R=sorted(b for b in fixed if b>>z&1)
    assert len(L)==len(R)==5
    sig=collections.defaultdict(list)
    for p in range(18):
      if p not in (16,17,z):sig[(tuple(i for i,b in enumerate(L) if b>>p&1),tuple(i for i,b in enumerate(R) if b>>p&1))].append(p)
    out=[];F=set(fixed)
    for a in itertools.permutations(range(5)):
      for b in itertools.permutations(range(5)):
        # Membership signatures give the exact necessary/sufficient block-preserving bijections.
        opts=[]
        for (u,v),S in sig.items():
            w=(tuple(sorted(a[i] for i in u)),tuple(sorted(b[i] for i in v)))
            T=sig.get(w,[])
            if len(T)!=len(S):break
            opts.append((S,list(itertools.permutations(T))))
        else:
            for ts in itertools.product(*(o for _,o in opts)):
                mp={16:16,17:17,z:z}
                for (S,_),T in zip(opts,ts):mp.update(zip(S,T))
                assert len(set(mp.values()))==18
                def mv(m):return sum(1<<mp[i] for i in range(18) if m>>i&1)
                if {mv(v) for v in fixed}==F:out.append(tuple(mp[i] for i in range(18)))
    out=sorted(set(out));assert tuple(range(18)) in out;return out

if __name__=='__main__':
 for i,(kind,rs,(z,fixed)) in enumerate(cases()):
    data=[tuple(json.loads(l))for l in open(f'link-completions-{i}.jsonl')];t0=time.monotonic()
    if not data:continue
    g=automorphisms(kind,z,fixed);masks={b for B in data for b in B};maps=[{b:sum(1<<p[j] for j in range(18) if b>>j&1) for b in masks}for p in g]
    reps={min(tuple(sorted(mp[b] for b in B))for mp in maps)for B in data};print(json.dumps(dict(case=i,raw=len(data),automorphisms=len(g),representatives=len(reps),sec=time.monotonic()-t0)),flush=True)
    with open(f'link-reps-{i}.jsonl','w')as f:
        for v in sorted(reps):f.write(json.dumps(v)+'\n')
