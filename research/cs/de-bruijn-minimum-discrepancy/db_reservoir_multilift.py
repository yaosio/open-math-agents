"""Try to lift ALL transitions of a small full-length ICR-orbit core by
duplicating one cyclic coordinate. Exact CSP over insertion positions.
If successful, repeating the same insertion gives an arbitrary-length
core (not yet full order induction)."""
import sys,json,itertools,time
from collections import defaultdict
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool
from db_reservoir_domains import domains
def lift(n,k,r,lo,data,N,count=10):
    W,B,O,oid,D,*_=domains(n,k,r,lo)
    p={int(s):t for s,t in data['next'].items()};d={int(s):tuple(z)for s,z in data['buffers'].items()};C=set(data['core_orbits'])
    assert set(p)=={s for o in C for s in O[o]}
    m=k**(n-1);M=k**(N-1);F=lambda s:s%m*k+(s//m+1)%k;FI=lambda s:(s%k-1)%k*m+s//k
    G=lambda s:s%M*k+(s//M+1)%k
    def encode(w):return sum(int(a)*k**(len(w)-i-1)for i,a in enumerate(w))
    pool=IDPool();cl=[];vs={};maps={};extra={};orbits={}
    for o in C:
        w=list(W[O[o][0]])
        opts=list(itertools.combinations_with_replacement(range(n),N-n))
        for j,opt in enumerate(opts):
            ins=[opt.count(i)for i in range(n)]
            a=encode([int(w[i])for i in range(n)for _ in range(1+ins[i])])
            q=[a];b=G(a)
            while b!=a:q.append(b);b=G(b)
            if len(q)*n!=len(O[o])*N:continue
            ss={s:q[((i//n)*N+i%n+sum(ins[:i%n]))%len(q)]for i,s in enumerate(O[o])}
            if len(set(ss.values()))!=len(O[o]):continue
            good=True
            for i,s in enumerate(O[o]):
                # Exact phase consistency, including shorter periodic orbit types.
                t=s;v=ss[s]
                for _ in range(1+ins[i%n]):v=G(v)
                if v!=ss[F(s)]:good=False;break
            if not good:continue
            vs[o,j]=pool.id();maps[o,j]=ss;orbits[o,j]=set(q)
        row=[v for (a,j),v in vs.items()if a==o]
        if not row:print('no allowed period-preserving insertions',o,flush=True);return
        cl+=CardEnc.equals(row,1,vpool=pool).clauses
    # Same-tail constraints on every successor permutation.
    pairs=set()
    for s,t in p.items():
        u=FI(t);o=oid[s];oo=oid[u]
        if s==u:continue
        for a in [j for (p,j) in vs if p==o]:
            for b in [j for (p,j) in vs if p==oo]:
                if maps[o,a][s]%M!=maps[oo,b][u]%M:
                    pairs.add(tuple(sorted((vs[o,a],vs[oo,b]))))
    for a,b in pairs:cl.append([-a,-b])
    # Different core orbits must not map to the same ICR orbit.
    for (o,j),(oo,b) in itertools.combinations(vs,2):
        if o!=oo and orbits[o,j]&orbits[oo,b]:cl.append([-vs[o,j],-vs[oo,b]])
    target=encode([0]*(N-N//2)+[3]*(N//2))
    row=[v for key,v in vs.items()if target in orbits[key]]
    if not row:print('target half-weight orbit not liftable');return
    cl.append(row)
    print('core lift CSP',n,'->',N,'vars',len(vs),'clauses',len(cl),'tail incompatibilities',len(pairs),flush=True)
    with Solver(name='cadical195',bootstrap_with=cl)as S:
        for i in range(count):
            if not S.solve():print('UNSAT after',i,'solutions',flush=True);break
            model=set(S.get_model());J={o:j for (o,j),v in vs.items()if v in model}
            sm={s:t for o,j in J.items()for s,t in maps[o,j].items()};Q=set.union(*(orbits[o,j]for o,j in J.items()))
            pp={s:G(s)for s in Q};dd={sm[s]:z for s,z in d.items()}
            for s,t in p.items():
                u=FI(t);assert sm[s]%M==sm[u]%M
                pp[sm[s]]=G(sm[u])
                x=G(sm[u]);steps=0
                while x!=sm[t]:
                    assert x not in dd;dd[x]=d[t];x=G(x);steps+=1
                    assert steps<=N-n
            assert set(dd)==Q and set(pp.values())==Q
            cycles=[];rem=set(Q)
            while rem:
                a=min(rem);q=[a];rem.remove(a);b=pp[a]
                while b!=a:q.append(b);rem.remove(b);b=pp[b]
                cycles.append(q)
            # Verify buffers at all lifted words, and every actual transition.
            for s in Q:
                w=[s//k**(N-1-j)%k for j in range(N)]
                z=dd[s];H=[w.count(a)+z[a]for a in range(k)]
                for j,l in enumerate(lo,1):
                    for a in range(k):
                        x=sum(H[(a+i)%k]for i in range(j));assert l<=x<=l+N
                z2=list(z);z2[(w[0]+1)%k]+=1;z2[pp[s]%k]-=1
                assert tuple(z2)==dd[pp[s]] and s%M==pp[s]//k
            print('FOUND VERIFIED lifted core',i,'gaps',J,'cycles',list(map(len,cycles)),flush=True)
            W2,B2,O2,oid2,D2,*_=domains(N,k,r,lo);C2=sorted({oid2[s]for s in Q})
            assert Q=={s for o in C2 for s in O2[o]}
            json.dump({'core_orbits':C2,'buffers':dd,'next':pp,'cycles':cycles,'r':r,'lo':lo,'gaps':J},open(f'dbmultilift-{N}-{k}-{i}.json','w'))
            S.add_clause([-vs[o,j]for o,j in J.items()])
if __name__=='__main__':
    n,k,r,N=map(int,sys.argv[1:5]);lo=list(map(int,sys.argv[5].split(',')));d=json.load(open(sys.argv[6]));lift(n,k,r,lo,d.get('core',d),N)
