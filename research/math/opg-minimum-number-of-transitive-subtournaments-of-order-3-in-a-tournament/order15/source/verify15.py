"""Independent certificate reconstruction for n15 via transitive greedy S.
Requires audited K7 capacity tables and explicit generalized witness banks.
No solver or CEGIS import."""
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
import argparse,json,hashlib
C=combinations
P=list(permutations(range(4)))
N=15;E=list(C(range(N),2));T=list(C(range(N),3))
EI={e:i+1 for i,e in enumerate(E)};TI={t:i+106 for i,t in enumerate(T)}
SM=list(C((12,13,14),2));S=set((12,13,14))
def em(edges):return sum(1<<(EI[e]-1) for e in set(edges))
SE=em(SM)
ALLOC=[tuple(sum(1<<j for j,x in enumerate(a) if x==g) for g in range(3)) for a in product(range(3),repeat=3)]
assert len(set(ALLOC))==27

def check_profiles(raw,upper,zero=False):
    from array import array
    data=Path(raw).read_bytes();assert len(data)==8*(1<<21)
    # Check low-profile classification per orientation, not just histogram.
    LE=list(C(range(7),2));ix={e:i for i,e in enumerate(LE)}
    profiles=[set(),set()];hist=[Counter(),Counter()];mins=[7]*8;low=Counter()
    for m in range(1<<21):
        p=tuple(data[8*m:8*m+8])
        if p[0]<=3:
            out=sum(all(m>>ix[v,s]&1 for s in (4,5,6)) for v in range(4))
            inc=sum(all(not(m>>ix[v,s]&1) for s in (4,5,6)) for v in range(4))
            assert min(out,inc)>=1
            if p[0]<=2:assert min(out,inc)>=2
            low[p[0],out,inc]+=1
        cyc=int(m>>18 in (2,5))
        if p not in profiles[cyc]:
            assert all(p[i]<=p[j] for i in range(8) for j in range(8) if i&j==i)
            for i,x in enumerate(p):assert 0<=x<=7;mins[i]=min(mins[i],x)
        profiles[cyc].add(p);hist[cyc][p]+=1
    assert len(profiles[0])==26 and len(profiles[1])==21
    assert mins==[2,3,3,4,3,4,4,5]
    print('all 2^21 capacity vectors verify low profile implications; histograms',list(map(len,profiles)), 'minima',mins,'low',dict(low))
    # Group permutations + inherent reversal of shared labels of transitive S.
    gp=list(permutations(range(3)))
    def par(g):return sum(g[i]>g[j] for i,j in C(range(3),2))%2
    def revp(p,rev):
        # swapping S endpoints swaps shared-edge bits 0 and 2
        return tuple(p[((i&1)<<2)|(i&2)|((i&4)>>2)] for i in range(8)) if rev else tuple(p)
    def maxsum(ps):return max(sum(ps[g][a[g]] for g in range(3)) for a in ALLOC)
    ps=sorted(profiles[0])
    for nc in (0,1):
        ub=upper[f'0{nc}'];assert all(maxsum(p)<14+nc for p in ub)
        expanded=set()
        for p in ub:
            for g in gp:
                for rev in (0,1):
                    if nc and rev!=par(g):continue
                    expanded.add(tuple(revp(p[g[i]],rev) for i in range(3)))
        fail=0
        for q in product(ps,repeat=3):
            if zero:
                if any(p[0]<4 for p in q):continue
            elif any(p[0]<=2 for p in q) or sum(p[0]<=3 for p in q)>1:continue
            if maxsum(q)>=14+nc:continue
            fail+=1
            assert any(all(x<=y for a,b in zip(q,p) for x,y in zip(a,b)) for p in expanded)
        print('old cycle',nc, 'all ordered failing profiles',fail,'covered by',len(ub),'merged bounds and',len(expanded),'symmetry variants')

def regen(case,ncyc,bank,upper,out,zero=False):
    clauses=[];nv=560
    def fresh():
        nonlocal nv
        nv+=1;return nv
    f={(12,13):1,(12,14):1,(13,14):1}
    if ncyc:f.update({(0,4):1,(4,8):1,(0,8):0})
    clauses.extend([[EI[e]*(1 if x else -1)] for e,x in sorted(f.items())])
    for t in T:
        es=list(C(t,2))
        for bits in product((0,1),repeat=3):
            d=Counter(a if b else z for (a,z),b in zip(es,bits))
            cyc=all(d[v]==1 for v in t)
            clauses.append([EI[e]*(-1 if b else 1) for e,b in zip(es,bits)]+[TI[t]*(1 if cyc else -1)])
    L=lambda i,j:i^j if case=='xor' else(i+j)%4
    Lset={(i,4+j,8+L(i,j)) for i in range(4) for j in range(4)}
    prior=Lset-({(0,4,8)} if ncyc else set())
    clauses.extend([[-TI[t]] for t in sorted(prior)])
    # Independently enumerate Latin autotopisms from design incidence.
    # p,q determine r uniquely by row 0; test all 16 cells.
    autos=[]
    for p,q in product(P,repeat=2):
        if ncyc and (p[0]!=0 or q[0]!=0):continue
        r=tuple(L(p[0],q[j]) for j in range(4))
        if all(L(p[i],q[j])==r[L(i,j)] for i in range(4) for j in range(4)):
            autos.append((p,q,r))
    assert len(autos)==({('xor',0):96,('plus',0):32,('xor',1):6,('plus',1):2}[case,ncyc])
    # Lex-minimize A in its projection, then B via autotopisms fixing A.
    # Encode exact prefix equality (not the one-way search encoding).
    for g,ps in ((0,sorted({a[0] for a in autos})),(1,sorted({a[1] for a in autos if a[0]==tuple(range(4))}))):
        V=list(range(4*g,4*g+4))+[12,13,14];es=[e for e in C(V,2) if not set(e)<=S]
        for p in ps:
            if p==tuple(range(4)):continue
            mp={v:4*g+p[i] for i,v in enumerate(V[:4])}|{v:v for v in S}
            prev=None
            for e in es:
                x=EI[e];a,b=(mp[v] for v in e);y=EI[min(a,b),max(a,b)]*(1 if a<b else -1)
                if x==y:continue
                pre=[] if prev is None else [-prev]
                clauses.append([*pre,-x,y])
                if x==-y:break
                z=fresh();clauses += [[*pre,-x,-y,z],[*pre,x,y,z],[-z,-x,y],[-z,x,-y]]
                if prev is not None:clauses.append([-z,prev])
                prev=z
    # Greedy S has at most one uniformly dominating vertex; reversal may swap sides.
    sides=[[],[]]
    for v in range(12):
        xs=[EI[v,s] for s in sorted(S)]
        for side in (0,1):
            lits=[x if side else -x for x in xs];u=fresh();sides[side].append(u)
            clauses.append([u,*[-x for x in lits]])
            clauses.extend([[-u,x] for x in lits])
    z=fresh()
    if zero:
        for a in sides[0]:clauses.append([-z,-a])
        for a in sides[1]:clauses.append([z,-a])
    else:
        for a,b in C(sides[0],2):clauses.append([-z,-a,-b])
        for a,b in C(sides[1],2):clauses.append([z,-a,-b])
    # Independent disjoint-packing lists via recursively adding the least
    # remaining triangle in increasing order, explicit unordered edge sets.
    gps=[tuple(range(4*g,4*g+4))+(12,13,14) for g in range(3)]
    gpms=[em(C(V,2)) for V in gps];allpacks=[]
    for V in gps:
        ts=list(C(V,3));items=[(TI[t],em(C(t,2))) for t in ts];outp=[[] for _ in range(8)]
        def extend(start,ids,used):
            outp[len(ids)].append((tuple(ids),used))
            for i in range(start,len(items)):
                t,m=items[i]
                if not m&used:extend(i+1,ids+[t],used|m)
        extend(0,[],0);assert sum(map(len,outp))==5596
        allpacks.append(outp)
    ubvars={};sel=[]
    for ub in upper[f'0{ncyc}']:
        q=fresh();sel.append(q)
        for g,p in enumerate(ub):
            key=g,tuple(p)
            if key not in ubvars:
                u=fresh();ubvars[key]=u
                # Check all exact disallowed packings (not inherited pruning).
                # Reduce by minimal violating subsets, independently via explicit subset test.
                mins=set()
                for k in range(1,8):
                    for ids,m in allpacks[g][k]:
                        sh=sum(1<<i for i,e in enumerate(SM) if m&em([e]))
                        if k<=p[sh]:continue
                        if any(x in mins for j in range(1,k) for x in C(ids,j)):continue
                        mins.add(ids);clauses.append([-u,*ids])
            clauses.append([-q,ubvars[key]])
    clauses.append(sel);base=len(clauses)
    # Generalized construction variables: only lower implications needed.
    pv={};caps={}
    def packvar(p):
        if p not in pv:
            v=fresh();pv[p]=v;clauses.append([v,*p])
        return pv[p]
    def cap(g,k,F):
        key=(g,k,F)
        if key in caps:return caps[key]
        q=[packvar(ids) for ids,m in allpacks[g][k] if not m&F]
        assert q
        v=fresh();caps[key]=v
        clauses.extend([[-w,v] for w in q])
        return v
    h=Counter();signatures=set()
    for ids in bank['templates']:
        assert len(ids)==30 and len(set(ids))==30 and all(0<=i<455 for i in ids)
        tris=[T[i] for i in ids];es=[e for t in tris for e in C(t,2)];assert len(set(es))==90
        kept=prior&set(tris);rem=len(prior)-len(kept);h[rem]+=1;assert rem<=4
        local=[[],[],[]];cross=[]
        for t in tris:
            if t in kept:continue
            contain=[g for g,V in enumerate(gps) if set(t)<=set(V)]
            if contain:local[contain[0]].append(t)
            else:cross.append(t)
        shared=[em(e for t in ps for e in C(t,2) if set(e)<=S) for ps in local]
        assert not(shared[0]&shared[1] or shared[0]&shared[2] or shared[1]&shared[2])
        crossmask=em(e for t in cross for e in C(t,2));assert not crossmask&em(e for t in kept for e in C(t,2))
        counts=tuple(map(len,local));sig=(tuple(sorted(cross)),counts,tuple(shared))
        assert sig not in signatures;signatures.add(sig)
        assert len(kept)+len(cross)+sum(counts)==30
        z=[TI[t] for t in sorted(cross)]
        for g,k in enumerate(counts):
            if not k:continue
            forbidden=(crossmask&gpms[g])|(SE^shared[g])
            assert not forbidden&em(e for t in local[g] for e in C(t,2))
            z.append(-cap(g,k,forbidden))
        clauses.append(z)
    text=f'p cnf {nv} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)
    Path(out).write_text(text)
    print(case,ncyc,len(bank['templates']),'witnesses',dict(h),'base clauses',base,'vars',nv,'total clauses',len(clauses),'sha256',hashlib.sha256(text.encode()).hexdigest())

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--raw');p.add_argument('--upper',required=True);p.add_argument('--case');p.add_argument('--cyc',type=int);p.add_argument('--bank');p.add_argument('--out');p.add_argument('--zero',action='store_true');a=p.parse_args()
    ub=json.load(open(a.upper))
    if a.raw:check_profiles(a.raw,ub,a.zero)
    if a.case:regen(a.case,a.cyc,json.load(open(a.bank)),ub,a.out,a.zero)
