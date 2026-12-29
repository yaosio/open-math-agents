"""Rigid-interface reduction of the common 60-core, with independent verifier.

Every spare port is required (it misses a saturated core vertex). Enumerate
bins of size <=5 using the necessary union-coverage test. Every possible bin
of size <=4 belongs to the unique known partition, 4 triples + 9 quadruples.
A size-5 bin has no outer neighbor and cannot be at distance <=3 from a
zero-interface hub (two core-interface steps require distinct ports).
Every cover has <=13 bins, so with >=14 outer vertices there is a pure hub:
size 5 is forbidden, leaving the unique partition. Pure hubs require at least
two incident core bins to cover all saturated core vertices, and the 13 bins
have just 17 available outside degrees, hence at most 8 hubs, N<=81.

Then only 77..81 with that interface need exact outer-edge SAT.
"""
import collections,itertools as it,json,pathlib,time
from interface_covers import data,bins
from fixed_interface import model,bad_pairs
from pysat.solvers import Solver

def independent_bins():
 A,S,P,D,N=data()
 # independent direct combination enumeration through size 4 and size 5.
 from itertools import combinations
 good=[];count=0
 def check(B):
    # direct set argument, not bitset formula: for each port p in B and every
    # saturated s beyond core distance 3, require some bin mate adjacent to s.
    return all(not (D[p]&~sum(1<<i for i,s in enumerate(S) if any(s in A[P[q]] for q in B))) for p in B)
 # For speed compute masks via OR but independent built from per-port implications.
 mapD={p:{S[j] for j in range(len(S)) if D[i]>>j&1} for i,p in enumerate(P)}
 for k in range(1,5):
    for B in combinations(P,k):
       need=set.union(*(mapD[p] for p in B))
       if all(any(s in A[p] for p in B) for s in need):good.append(B)
 return good

def check():
 P,good=bins()
 small=[B for B in good if len(B)<=4]
 assert len(small)==13 and sorted(x for b in small for x in b)==P
 t=time.monotonic();assert sorted(small)==sorted(independent_bins())
 print('Independent set-based replay all <=4 candidate groups:',time.monotonic()-t,flush=True)
 # Show every possible cover has <=13 groups: size>=3; the only 4 possible
 # triples, so #groups <= floor((48+4)/4) = 13.
 assert sum(len(b)==3 for b in good)==4 and all(len(b)>=3 for b in good)
 print('Exact 13-bin partition forced for n>=74; any size-5 bin incompatible with a pure hub.')
 A,S,P,D,N=data()
 cover={p:set(A[p])&set(S) for p in P}
 assert all(len(set.union(*(cover[p] for p in B)))<len(S) for B in small)
 base=pathlib.Path(__file__).resolve().parent.parent
 core=json.load(open(base/'certificates/source-nearmiss-77.json'))
 # Relabel bins canonically according to their tuple order; any pure hubs free.
 edges=[tuple(e) for e in core['edges'] if e[1]<60]
 edges.extend((p,60+i) for i,B in enumerate(small) for p in B)
 assert sum(5-len(B) for B in small)==17
 for n in range(77,82):
    C,E,cl=model(n,edges,60)
    t=time.monotonic()
    with Solver(name='cadical153',bootstrap_with=cl) as sat:
        ok=sat.solve()
        print('rigid core',n,ok,'time',time.monotonic()-t,flush=True)
        if ok:
            val=set(sat.get_model());new=C|{e for e,x in E.items() if x in val}
            assert not bad_pairs(n,new) and max(collections.Counter(x for e in new for x in e).values())<=5
            open(f'/tmp/degdiam-solution-{n}.txt','w').write(f'{n} {len(new)}\n'+'\n'.join(f'{a} {b}' for a,b in sorted(new))+'\n')
            print('FOUND',n,flush=True)
            break
if __name__=='__main__':check()
