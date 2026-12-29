"""Certify all placements and outer caps of small cyclically-four-connected planar atoms.
Each accepted atlas of atoms yields an infinite 3-sum-tree class, not merely a finite graph-size bound.
"""
from atom_interval_cover import all_placements
from tight_trianglefree import triangle_free
from mixed_core import graph
from itertools import combinations
from collections import Counter
import time,json,sys

def cyclic4(G):
    n,A=graph(G)
    for cut in combinations(range(len(G)),3):
        E=set(cut);seen={0};q=[0]
        for u in q:
            for v,e in A[u]:
                if e not in E and v not in seen:seen.add(v);q.append(v)
        if 1<len(q)<n-1:return False
    return True
if __name__=='__main__':
    start=time.monotonic();out=[]
    for n in map(int,sys.argv[1:] or [8,10,12,14,16]):
        S=Counter()
        for G in triangle_free(n):
            if not cyclic4(G):continue
            S['atoms']+=1;rows=[]
            for v in range(n):
                cert,bad=all_placements(G,v,S,time.monotonic()+10)
                rows.append(dict(outer=v,cert=cert,bad=bad))
                if bad is not None:S['failed_caps']+=1;print('FAIL OR TIMEOUT',n,S['atoms'],v,{k:w for k,w in bad.items() if k not in ['partial','responses']},flush=True)
                S['caps']+=1
            out.append(dict(edges=G,caps=rows))
        print(n,S,'elapsed',time.monotonic()-start,flush=True)
    json.dump(out,open('prism-hamilton/notes/cyclic4-atom-atlas.json','w'))
