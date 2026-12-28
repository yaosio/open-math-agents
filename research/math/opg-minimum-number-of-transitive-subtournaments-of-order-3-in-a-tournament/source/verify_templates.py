"""Independent CNF reconstruction and structural check for finite TT3 covers.
No template generator, ctypes, PySAT or solver import. The RUP checker verifies
unsatisfiability separately from this file's construction checks.
"""
import itertools,json,sys,hashlib
from pathlib import Path
from collections import Counter
C=itertools.combinations

def normal(n,case):
    f={}
    if n==11:
        groups=([0,1,2,3],[4,5,6,7],[8,9,10]) if case in ('tt','cyc') else ([0,1,2,3],[4,5,6],[7,8,9])
        for g in groups:
            for a,b in C(g,2):f[a,b]=1
        if case in ('tt','cyc'):f[0,4]=1
        if case=='cyc':f[8,10]=0
    elif n==12:
        for g in [range(4),range(4,8)]:
            for a,b in C(g,2):f[a,b]=1
        f[0,4]=1
        if case in ('ttt','ttc'):
            for a,b in C(range(8,12),2):f[a,b]=1
            f[0,8]=int(case=='ttt');f[4,8]=1
        elif case in ('source','mixed'):
            f.update({(8,9):1,(9,10):1,(8,10):0,(8,11):0,(9,11):int(case=='mixed'),(10,11):int(case=='mixed')})
        else:raise ValueError(case)
    else:raise ValueError(n)
    return f

def regen(n,case,kind,templates,path):
    E=list(C(range(n),2));T=list(C(range(n),3));EI={e:i+1 for i,e in enumerate(E)};TI={t:i+1+len(E) for i,t in enumerate(T)}
    f=normal(n,case);clauses=[[EI[e]*(1 if b else -1)] for e,b in f.items()]
    if n==11 and case=='no4':
        clauses += [[TI[t] for t in C(q,3)] for q in C(range(4,11),4)]
    # Independently compute cyclic predicate by vertex outdegrees.
    for t in T:
        a,b,c=t;es=[(a,b),(a,c),(b,c)]
        for bits in itertools.product((0,1),repeat=3):
            out={v:0 for v in t}
            for (u,v),bit in zip(es,bits):out[u if bit else v]+=1
            cyc=all(v==1 for v in out.values())
            clauses.append([EI[e]*(-1 if bit else 1) for e,bit in zip(es,bits)]+[TI[t]*(1 if cyc else -1)])
    seen=set()
    for p in templates:
        triples=[T[i] for i in p];assert len(set(p))==len(p);arcs=[e for t in triples for e in C(t,2)];assert len(set(arcs))==len(arcs)
        counts=Counter(v for t in triples for v in t)
        if kind=='factor11':
            assert len(triples)==15 and sorted(counts.values())==[3]*5+[5]*6
            A={v for v in counts if counts[v]==3};B=set(range(n))-A
            assert all(len(A&set(t))==1 for t in triples)
            assert set(C(sorted(B),2)) <= set(arcs)
            for a in A:assert {v for t in triples if a in t for v in t if v!=a}==B
            fail=3
        elif kind=='match12':
            assert len(triples)==17
            assert any(not(set(C(s,2))&set(arcs)) for s in C(range(n),4));fail=1
        elif kind=='latin12':
            assert len(triples)==16
            # Unused arcs form three disjoint complete K4 components.
            leave=set(E)-set(arcs);parts=[];unseen=set(range(n))
            while unseen:
                v=min(unseen);comp={v}|{y if x==v else x for x,y in leave if v in (x,y)}
                assert len(comp)==4 and set(C(sorted(comp),2))<=leave
                assert not any((x in comp)!=(y in comp) for x,y in leave)
                parts.append(comp);unseen-=comp
            assert len(parts)==3
            assert all(all(len(set(t)&s)==1 for s in parts) for t in triples);fail=2
        else:raise ValueError(kind)
        z=[TI[t] for t in triples]
        # >=fail cyclic triples iff every subset obtained by dropping fail-1 has one.
        clauses += [[v for i,v in enumerate(z) if i not in removed] for removed in C(range(len(z)),fail-1)]
        seen.add(tuple(sorted(p)))
    text=f'p cnf {len(E)+len(T)} {len(clauses)}\n'+''.join(' '.join(map(str,q))+' 0\n' for q in clauses)
    Path(path).write_text(text);print(case,kind,len(templates),'valid templates',len(seen),'distinct',len(clauses),'clauses',hashlib.sha256(text.encode()).hexdigest())

if __name__=='__main__':
    n=int(sys.argv[1]);case=sys.argv[2];kind=sys.argv[3];data=json.load(open(sys.argv[4]));regen(n,case,kind,data.get('template_triples',data.get('templates')),sys.argv[5])
