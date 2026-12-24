#!/usr/bin/env python3
"""Exact Boolean encoding of 50-block completion of a central link.
Triple packing clauses, pair/point capacity cardinalities, target exactly 50.
Cardinality encoding via python-sat and CaDiCaL; timeout means unknown.
"""
import os,itertools,json,sys,time,collections
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver

def sub(b,k):return [sum(1<<i for i in t)for t in itertools.combinations([i for i in range(18)if b>>i&1],k)]
def encode(B,kind,target=50,automorphisms=()):
    cand=[];seen={t for b in B for t in sub(b,3)}
    for s in itertools.combinations([i for i in range(18)if i!=16],5):
        b=sum(1<<i for i in s)
        if all(t not in seen for t in sub(b,3)):cand.append(b)
    v=IDPool(start_from=len(cand)+1);cnf=CNF()
    e={'seq':EncType.seqcounter,'km':EncType.kmtotalizer,'card':EncType.cardnetwrk}[kind]
    for k,cap in [(3,1),(2,5),(1,20)]:
        ix=collections.defaultdict(list)
        for j,b in enumerate(cand,1):
            for t in sub(b,k):ix[t].append(j)
        for t,g in ix.items():
            r=cap-sum((t&b)==t for b in B)
            if r==1:cnf.extend([[-a,-b] for a,b in itertools.combinations(g,2)])
            elif len(g)>r:cnf.extend(CardEnc.atmost(g,bound=r,vpool=v,encoding=e).clauses)
    # Exactly 50, no need to consider larger completion because a subset suffices.
    cnf.extend(CardEnc.equals(lits=list(range(1,len(cand)+1)),bound=target,vpool=v,encoding=e).clauses)
    # A globally lexicographically minimal selected bit-vector under the link's
    # automorphism group satisfies every selected lex leader; verified maps preserve
    # the candidate universe. This excludes only relabeled duplicates.
    by={b:i for i,b in enumerate(cand,1)}
    for p in automorphisms:
        mapped=[by[sum(1<<p[k]for k in range(18)if b>>k&1)]for b in cand]
        prefix=v.id();cnf.append([prefix])
        for a,b in enumerate(mapped,1):
            if a==b:continue
            cnf.append([-prefix,-a,b]);nxt=v.id()
            cnf.append([-prefix,a,b,nxt]);cnf.append([-prefix,-a,-b,nxt]);prefix=nxt
    return cand,cnf
if __name__=='__main__':
 i=int(sys.argv[1]);kind=sys.argv[2]if len(sys.argv)>2 else 'km';sol=sys.argv[3]if len(sys.argv)>3 else 'cadical195';R=[json.loads(l)for l in open('link-iso-reps.jsonl')];B=R[i];t=time.monotonic();G=json.load(open('link-automorphisms.json'))[i] if len(sys.argv)>4 and sys.argv[4]=='sym' else [];c,F=encode(B,kind,automorphisms=G);print('type',i,'candidate',len(c),'vars',F.nv,'clauses',len(F.clauses),'encoding',kind,'solver',sol,'seconds',time.monotonic()-t,flush=True)
 with Solver(name=sol,bootstrap_with=F.clauses)as s:
    r=s.solve();print('verdict',r,'seconds',time.monotonic()-t,'stat',s.accum_stats(),flush=True)
    if r:
      m=set(l for l in s.get_model()if l>0);out=B+[b for j,b in enumerate(c,1)if j in m];assert len(out)==70 and len(set(out))==70 and all((a&b).bit_count()<=2 for a,b in itertools.combinations(out,2));open('sat-candidate.txt','w').write(''.join(format(b,'018b')+'\n'for b in out));print('FOUND 70',flush=True)
