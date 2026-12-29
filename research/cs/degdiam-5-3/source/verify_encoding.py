"""Positive-control verification of exact DNF, factorized, and symmetry clauses.
Relabel known near-miss into canonical symmetry order, drop only its explicitly
verified bad pairs, and pin the known graph. All exact clauses must be SAT.
"""
import json,itertools as it
from pathlib import Path
from region_repair import build,REGIONS
from fixed_interface import bad_pairs
from pysat.solvers import Solver

def canonical(n,E,free):
    E=set(map(tuple,E))
    def relabel(mapping):
        nonlocal E
        E={tuple(sorted((mapping.get(a,a),mapping.get(b,b)))) for a,b in E}
    for k in free:
        R=REGIONS[k]
        bins=sorted({b for a,b in E if a in R and b>=60})
        ordered=sorted(bins,key=lambda b:min(a for a in R if (a,b) in E))
        relabel(dict(zip(ordered,bins)))
    pure=[v for v in range(60,n) if not any(a<60 and b==v for a,b in E)]
    bins=sorted(set(range(60,n))-set(pure))
    order=sorted(pure,key=lambda u:tuple(tuple(sorted((u,v))) in E for v in bins),reverse=True)
    relabel(dict(zip(order,pure)))
    return E

def test():
    for n in [77,78]:
        j=json.load(open(Path(__file__).resolve().parent.parent/f'certificates/source-nearmiss-{n}.json'))
        E=set(map(tuple,j['edges']))
        for free in [[],[0],[1],[2],[3],[0,1],[0,2,3],[0,1,2,3]]:
            Q=canonical(n,E,free);bad=bad_pairs(n,Q)
            assert len(bad)==len(j['bad'])
            for fact in [False,True]:
                F,L,C=build(n,E,free,factorized=fact,allowed_bad=bad)
                assert F<=Q<=F|set(L)
                ass=[x if e in Q else -x for e,x in L.items()]
                with Solver(name='cadical153',bootstrap_with=C) as s:
                    assert s.solve(assumptions=ass),(n,free,fact)
    print('All 32 known-near-miss positive controls passed, including canonical relabeling.')
if __name__=='__main__':test()
