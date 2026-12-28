"""Independent n14 repair certificate checker. See order13 checker for
anchored Latin normalization. The four branch types are necessary for failure
of the three K6s to jointly supply 10 (0 cross cycles) or 11 (1 cycle) TT3s.
"""
import itertools,json,sys,hashlib
from pathlib import Path
from collections import Counter
from pathlib import Path as _Path
sys.path.insert(0,str(_Path(__file__).resolve().parents[2] / "order13" / "source"))
from verify13repair import normalize_latin
C=itertools.combinations

def regen(case,ncyc,branch,data,path):
    N=14;E=list(C(range(N),2));T=list(C(range(N),3));EI={e:i+1 for i,e in enumerate(E)};TI={t:i+92 for i,t in enumerate(T)}
    clauses=[[EI[12,13]]]
    if ncyc:clauses += [[EI[0,4]],[EI[4,8]],[-EI[0,8]]]
    for t in T:
        es=list(C(t,2))
        for b in itertools.product((0,1),repeat=3):
            d=Counter(u if k else v for (u,v),k in zip(es,b));cyc=all(d[u]==1 for u in t)
            clauses.append([EI[e]*(-1 if k else 1) for e,k in zip(es,b)]+[TI[t]*(1 if cyc else -1)])
    L=[(i,j+4,8+(i^j if case=='xor' else (i+j)%4)) for i in range(4) for j in range(4)]
    assert len({e for t in L for e in C(t,2)})==48
    prior=set(L[ncyc:]);clauses += [[-TI[t]] for t in L[ncyc:]]
    def forbid(g,k,avoid):
        V=tuple(range(4*g,4*g+4))+(12,13)
        ts=[t for t in C(V,3) if not avoid or not {12,13}<=set(t)]
        cnt=0
        for pack in C(ts,k):
            if all(len(set(a)&set(b))<=1 for a,b in C(pack,2)):
                clauses.append([TI[t] for t in pack]);cnt+=1
        return cnt
    if branch=='d':assert forbid(0,3,True)==48
    elif branch=='ccc':
        for g in range(3):assert forbid(g,4,False)==30
    elif branch=='noa':
        for g in range(3):assert forbid(g,4,True)==6
    elif branch=='onea':
        for g in (1,2):assert forbid(g,4,False)==30
    else:raise ValueError(branch)
    first=len(clauses);hist=Counter();seen=set();packvars={};capacity={};nvar=455
    def goodpack(ts):
        nonlocal nvar
        key=tuple(sorted(TI[t] for t in ts))
        if key not in packvars:
            nvar+=1;v=nvar;packvars[key]=v
            # v means every constituent is noncyclic.
            clauses.append([v,*key])
            for c in key:clauses.append([-v,-c])
        return packvars[key]
    def cap(V,k,forbidden):
        nonlocal nvar
        key=(tuple(V),k,tuple(sorted(forbidden)))
        if key not in capacity:
            ts=[t for t in C(V,3) if not any(e in forbidden for e in C(t,2))]
            pv=[]
            for p in C(ts,k):
                # Check disjoint unordered pair sets, independently of the search code's intersection test.
                if len({e for t in p for e in C(t,2)})==3*k:pv.append(goodpack(p))
            assert pv
            nvar+=1;v=nvar;capacity[key]=v
            clauses.append([-v,*pv])
            for w in pv:clauses.append([-w,v])
        return capacity[key]
    for ids in data['templates']:
        assert len(ids)==26 and len(set(ids))==26 and all(0<=k<364 for k in ids)
        triangles=[T[k] for k in ids];assert len({e for q in triangles for e in C(q,2)})==78
        rem=prior-set(triangles);assert len(rem)<=3;hist[len(rem)]+=1
        groups=[tuple(range(4*g,4*g+4))+(12,13) for g in range(3)]
        local=[[],[],[]];cross=[];share=-1
        for t in triangles:
            contain=[i for i,V in enumerate(groups) if set(t)<=set(V)]
            if contain:
                assert len(contain)==1;g=contain[0];local[g].append(t)
                if 12 in t and 13 in t:assert share==-1;share=g
            elif t not in prior:cross.append(t)
        counts=tuple(map(len,local));cross=tuple(sorted(cross));signature=(cross,counts,share)
        assert signature not in seen;seen.add(signature)
        # Retain the prior transversals present in the representative witness;
        # they are known transitive and disjoint from local candidate packs.
        kept=prior&set(triangles);assert len(kept)+len(cross)+sum(counts)==26
        xc={e for t in cross for e in C(t,2)}
        assert not xc&{e for t in kept for e in C(t,2)}
        z=[TI[t] for t in cross]
        for g,V in enumerate(groups):
            if not counts[g]:continue
            forbid={e for e in xc if set(e)<=set(V)}
            if g!=share:forbid.add((12,13))
            assert not forbid&{e for t in local[g] for e in C(t,2)}
            z.append(-cap(V,counts[g],forbid))
        clauses.append(z)
    s=f'p cnf {nvar} {len(clauses)}\n'+''.join(' '.join(map(str,q))+' 0\n' for q in clauses)
    Path(path).write_text(s)
    print(case,ncyc,branch,len(data['templates']),'templates',len(seen),'distinct signatures; removed',dict(sorted(hist.items())),'base',first,'vars',nvar,'total',len(clauses),'sha256',hashlib.sha256(s.encode()).hexdigest())
    return first

if __name__=='__main__':
    normalize_latin()
    regen(sys.argv[1],int(sys.argv[2]),sys.argv[3],json.load(open(sys.argv[4])),sys.argv[5])
