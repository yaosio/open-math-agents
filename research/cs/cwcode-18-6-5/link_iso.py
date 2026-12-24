#!/usr/bin/env python3
"""Exact isomorphism quotient of maximum links, forgetting y,z (safe for refutation
or existence of any compatible completion). Individualization/refinement canonization
of incidence graphs; point types and block types distinct. No hash-only rejections.
"""
import collections,itertools,json,time
P=17
# 18 coordinates except anchor x=16. Relabel 17 -> 16.
def canon(B):
    masks=tuple((b&65535)|((b>>17&1)<<16)for b in B)
    nb=[[]for _ in range(P+len(masks))]
    for j,b in enumerate(masks):
        for i in range(P):
            if b>>i&1:nb[i].append(P+j);nb[P+j].append(i)
    calls=0
    def dfs(colors):
        nonlocal calls
        calls+=1
        while True:
            keys=[(colors[i],tuple(sorted(colors[j]for j in adj)))for i,adj in enumerate(nb)]
            dic={x:j for j,x in enumerate(sorted(set(keys)))};new=[dic[k]for k in keys]
            if len(set(new))==len(set(colors)):colors=new;break
            colors=new
        cells=collections.defaultdict(list)
        for i in range(P):cells[colors[i]].append(i)
        amb=[(len(cl),c,cl)for c,cl in cells.items()if len(cl)>1]
        if not amb:
            perm={v:i for i,v in enumerate(sorted(range(P),key=lambda v:colors[v]))};return tuple(sorted(sum(1<<perm[j]for j in range(P)if b>>j&1)for b in masks))
        _,_,cl=min(amb);r=[]
        for i in cl:
            c=colors[:];c[i]=max(c)+1;r.append(dfs(c))
        return min(r)
    return dfs([0]*P+[1]*len(masks)),calls
if __name__=='__main__':
    t0=time.monotonic();d={};n=0;calls=0
    for i in [2,3,4]:
      for l in open(f'link-reps-{i}.jsonl'):
        B=json.loads(l);C,k=canon(B);calls+=k;n+=1
        d.setdefault(C,B)
    # Independent metamorphic test: canon invariant under random coordinate permutations.
    import random
    rng=random.Random(7)
    for C,B in list(d.items())[:40]:
        for _ in range(3):
            p=list(range(18));q=[i for i in range(18)if i!=16];r=q[:];rng.shuffle(r);p=dict(zip(q,r));p[16]=16
            BB=[sum(1<<p[j]for j in range(18)if b>>j&1)for b in B];assert canon(BB)[0]==C
    with open('link-iso-reps.jsonl','w')as f:
        for B in d.values():f.write(json.dumps(B)+'\n')
    print(json.dumps(dict(input=n,canonical_types=len(d),nodes=calls,sec=time.monotonic()-t0)),flush=True)
