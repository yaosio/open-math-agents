#!/usr/bin/env python3
"""Independent SAT cross-checks on sample of refuted 35-block joint links and
exact reconstruction of candidates. SAT positives are always independently verified.
"""
import itertools,json,random,sys,time,collections,os
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
F=json.load(open('pair-flags.json'));P=list(itertools.permutations(range(3)));C=[sum(1<<i for i in s)for s in itertools.combinations(range(16),5)]
def reconstruct(i,j,m):
    p=[None]*16;p[15]=15
    for h in range(5):
        a=(m>>(5*h))&31
        for k in range(3):p[3*h+k]=3*(a//6)+P[a%6][k]
    return [(1<<16)|(1<<17)|(7<<(3*k)) for k in range(5)]+[(1<<16)|w for w in F[i]['rows']]+[(1<<17)|sum(1<<p[k]for k in range(16)if w>>k&1)for w in F[j]['rows']]
def sub(b,k):return [sum(1<<i for i in t)for t in itertools.combinations([i for i in range(16)if b>>i&1],k)]
def solve(i,j,m,enc='km'):
    ident=[i,j,m];B=reconstruct(i,j,m);assert len(B)==35 and all((a&b).bit_count()<=2 for a,b in itertools.combinations(B,2));c=[u for u in C if all((u&v).bit_count()<=2 for v in B)];v=IDPool(start_from=len(c)+1);cnf=CNF();e=EncType.kmtotalizer if enc=='km' else EncType.seqcounter
    for k,cap in [(3,1),(2,5),(1,20)]:
      ix=collections.defaultdict(list)
      for j,b in enumerate(c,1):
        for t in sub(b,k):ix[t].append(j)
      for t,g in ix.items():
        r=cap-sum((t&b)==t for b in B)
        if r==1:cnf.extend([[-a,-b] for a,b in itertools.combinations(g,2)])
        elif len(g)>r:cnf.extend(CardEnc.atmost(g,bound=r,vpool=v,encoding=e).clauses)
    cnf.extend(CardEnc.equals(list(range(1,len(c)+1)),bound=35,vpool=v,encoding=e).clauses)
    with Solver(name='cadical195',bootstrap_with=cnf.clauses)as s:
        t=time.monotonic();r=s.solve();print(json.dumps(dict(glue=ident,candidates=len(c),verdict=r,seconds=time.monotonic()-t)),flush=True)
        if r:
            m=set(l for l in s.get_model()if l>0);out=B+[b for j,b in enumerate(c,1)if j in m];assert len(out)==70 and all((a&b).bit_count()<=2 for a,b in itertools.combinations(out,2));open('independent-glue-candidate.txt','w').write(''.join(format(b,'018b')+'\n'for b in out));return True
    return False
if __name__=='__main__':
    if len(sys.argv)>3:solve(*(int(x)for x in sys.argv[1:4]));sys.exit()
    r=[tuple(map(int,l.split()))for l in itertools.islice(open('point-bound-survivors.txt'),0,10000,10)];unknown={tuple(map(int,l.split()[:3]))for l in open('branch-pilot-unknown.txt')};ref=[a for a in r if a[:3] not in unknown];print('sample refuted',len(ref),flush=True)
    for t in random.Random(37).sample(ref,20):
        if solve(*t[:3]):break
