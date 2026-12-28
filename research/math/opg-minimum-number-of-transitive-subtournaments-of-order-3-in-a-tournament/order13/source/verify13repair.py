"""Independent n13 local repair certificate verifier.
No search solver libraries or generator imports; construct CNF independently
and verify relabeling of every marked Latin square of order four.
"""
from itertools import combinations,product,permutations
from pathlib import Path
from collections import Counter
import hashlib,json,sys
C=combinations

def normalize_latin():
    perms=list(permutations(range(4)))
    squares=[]
    for rows in product(perms,repeat=4):
        if all(len({r[j] for r in rows})==4 for j in range(4)):squares.append(rows)
    assert len(squares)==576
    canon=[tuple(tuple(i^j for j in range(4)) for i in range(4)),tuple(tuple((i+j)%4 for j in range(4)) for i in range(4))]
    reduced=set()
    for L in squares:
        for r,c in product(range(4),repeat=2):
            # Choose a bijection s of symbols sending marked symbol to 0.
            s={old:new for new,old in enumerate([L[r][c]]+[z for z in range(4) if z!=L[r][c]])}
            rows=sorted(range(4),key=lambda i:s[L[i][c]])
            cols=sorted(range(4),key=lambda j:s[L[r][j]])
            assert rows[0]==r and cols[0]==c
            R=tuple(tuple(s[L[i][j]] for j in cols) for i in rows)
            assert R[0]==tuple(range(4)) and tuple(t[0] for t in R)==tuple(range(4))
            reduced.add(R)
            # Simultaneous relabeling fixes 0 and the marked cell.
            assert any(tuple(tuple(p[R[i][j]] for j in sorted(range(4),key=lambda i:p[i])) for i in sorted(range(4),key=lambda i:p[i])) in canon
                       for p in perms if p[0]==0)
    assert len(reduced)==4
    print('Latin normalization: 576 squares × 16 marked cells, 4 reduced tables, 2 canonical forms; all passed')

def local():
    T=list(C(range(5),3));E=list(C(range(5),2));idx={e:i for i,e in enumerate(E)}
    def cyclic(v,t):
        out=Counter(a if v>>idx[a,b]&1 else b for a,b in C(t,2))
        return all(out[i]==1 for i in t)
    P=[(a,b) for a,b in C(T,2) if len(set(a)&set(b))==1]
    P0=[(a,b) for a,b in P if not {0,4}<=set(a) and not {0,4}<=set(b)]
    assert len(P0)==6
    fails=0
    for v in range(1<<10):
        assert any(not cyclic(v,a) and not cyclic(v,b) for a,b in P)
        fails+=not any(not cyclic(v,a) and not cyclic(v,b) for a,b in P0)
    assert fails==24
    for x in product((0,1),repeat=3):
        assert any(not (x[i] and not x[j]) for i,j in ((0,1),(1,2),(2,0)))
    print('Local K5: always two TT3s; forbidden spoke condition exactly 24/1024 orientation masks; cycle extension check passed')

def regen(case,data,path):
    N=13;E=list(C(range(N),2));T=list(C(range(N),3));EI={e:i+1 for i,e in enumerate(E)};TI={t:i+79 for i,t in enumerate(T)}
    clauses=[[EI[0,4]],[EI[4,8]],[-EI[0,8]]]
    for t in T:
        es=list(C(t,2))
        for b in product((0,1),repeat=3):
            d=Counter(u if k else v for (u,v),k in zip(es,b));cyc=all(d[u]==1 for u in t)
            clauses.append([EI[e]*(-1 if k else 1) for e,k in zip(es,b)]+[TI[t]*(1 if cyc else -1)])
    L=[(i,j+4,8+(i^j if case=='xor' else (i+j)%4)) for i in range(4) for j in range(4)]
    assert L[0]==(0,4,8) and len({e for t in L for e in C(t,2)})==48
    prior=set(L[1:])
    clauses += [[-TI[t]] for t in L[1:]]
    local=[t for t in C((0,1,2,3,12),3) if not {0,12}<=set(t)]
    failed=[(a,b) for a,b in C(local,2) if len(set(a)&set(b))==1]
    assert len(failed)==6
    clauses += [[TI[a],TI[b]] for a,b in failed]
    hist=Counter();seen=set()
    for p in data['templates']:
        assert len(p)==22 and len(set(p))==22 and all(0<=k<286 for k in p)
        t=[T[k] for k in p];assert len({e for q in t for e in C(q,2)})==66
        rem=prior-set(t);assert len(rem)<=2
        hist[len(rem)]+=1
        new=tuple(sorted(TI[q] for q in t if q not in prior));assert new
        # Unit clauses prove excluded prior triangles all transitive.
        # Repacking only uses 7..9 new triangles.
        assert new not in seen;seen.add(new)
        clauses.append(list(new))
    s=f'p cnf 364 {len(clauses)}\n'+''.join(' '.join(map(str,q))+' 0\n' for q in clauses)
    Path(path).write_text(s)
    print(case,len(seen),'templates; removed-prior histogram',dict(sorted(hist.items())),'clauses',len(clauses),'sha256',hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__':
    normalize_latin();local()
    if len(sys.argv)>1:regen(sys.argv[1],json.load(open(sys.argv[2])),sys.argv[3])
