"""Automorphisms of fixed two-star incidence grids and deficit placement orbits."""
from itertools import permutations, product, combinations, combinations_with_replacement
from collections import defaultdict
from two_star import CASES,generate
import json,pathlib

def automorphisms(case):
    lab=case.labels[2:];target={ij:p for p,ij in enumerate(lab)}
    target_cols=defaultdict(list)
    for j in range(7):target_cols[tuple(i for i in range(7)if(i,j)in target)].append(j)
    perms=set()
    for swap in (False,True):
        E=[ij[::-1]if swap else ij for ij in lab]
        col_rows=[[i for i in range(7) if(i,j)in E]for j in range(7)]
        for rp0 in permutations(range(6)):
            rp=rp0+(6,)
            source_cols=defaultdict(list)
            for j in range(7):source_cols[tuple(sorted(rp[i]for i in col_rows[j]))].append(j)
            if source_cols.keys()!=target_cols.keys()or any(len(L)!=len(target_cols[key])for key,L in source_cols.items()):continue
            # dummy col must stay fixed (it has special role outside stars).
            Ks=list(source_cols)
            options=[]
            for key in Ks:
                src=source_cols[key];tgt=target_cols[key]
                options.append([q for q in permutations(tgt) if all((x==6)==(y==6)for x,y in zip(src,q))])
            for opts in product(*options):
                cp=[None]*7
                for key,q in zip(Ks,opts):
                    for x,y in zip(source_cols[key],q):cp[x]=y
                P=tuple(target[rp[i],cp[j]]for i,j in E)
                assert len(set(P))==25;perms.add(P)
    return sorted(perms)

def deficit_reps(case,P):
    normal_grid=[i for i,ij in enumerate(case.labels[2:])if 6 not in ij]
    S=set(combinations_with_replacement(normal_grid,2));out=[]
    while S:
        d=min(S);orb={tuple(sorted((p[d[0]],p[d[1]])))for p in P}
        S-=orb;out.append(d)
    return out

if __name__=='__main__':
    data={}
    for spec in CASES:
        c=generate(spec);P=automorphisms(c);D=deficit_reps(c,P)
        print(c.name,'aut',len(P),'deficit reps',len(D),'of',len(c.matrix)*(len(c.matrix)+1)//2,flush=True)
        data[c.name]={'perms':P,'deficits':D}
    pathlib.Path(__file__).with_name('symmetries.json').write_text(json.dumps(data))
