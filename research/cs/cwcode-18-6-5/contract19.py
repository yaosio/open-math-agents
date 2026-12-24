#!/usr/bin/env python3
"""Search cyclic 19-point packings then contract one position jointly.
Exact candidate refill over every extension of the damaged blocks, with unaffected blocks fixed.
"""
import itertools,random,time,sys,json
from collections import Counter
N=19; MASK=(1<<N)-1

def rot(b,j):return ((b<<j)|(b>>(N-j)))&MASK if j else b
def orbit(b):return tuple(sorted(rot(b,j) for j in range(N)))
def bits(b):return [i for i in range(N) if b>>i&1]
def trs(b):return (sum(1<<x for x in t) for t in itertools.combinations(bits(b),3))
def build():
    ts=sorted({min(orbit(sum(1<<x for x in t))) for t in itertools.combinations(range(N),3)})
    tr={x:i for i,t in enumerate(ts) for x in orbit(t)}
    oo=[]; seen=set()
    for t in itertools.combinations(range(N),5):
        b=sum(1<<i for i in t)
        if b in seen:continue
        o=orbit(b);seen.update(o)
        a=[tr[t] for t in trs(b)]
        if len(set(a))!=10:continue
        oo.append((sum(1<<i for i in a),o))
    return oo

def contract(base):
    intact=[b for b in base if not b>>18&1]
    short=[b&((1<<18)-1) for b in base if b>>18&1]
    opts=[[b|1<<i for i in range(18) if not b>>i&1 and all(((b|1<<i)&t).bit_count()<=2 for t in intact)] for b in short]
    # Exact max CSP by smallest-domain first + propagation. Goal ≥70.
    target=70-len(intact);best=[]; nodes=0
    def dfs(os,chosen):
        nonlocal best,nodes
        nodes+=1
        if len(chosen)>len(best):best=chosen[:]
        if len(chosen)>=target:return True
        if len(chosen)+sum(bool(x) for x in os)<target:return False
        idx=min((i for i,o in enumerate(os) if o),key=lambda i:len(os[i])); rest=os[:idx]+os[idx+1:]
        for v in os[idx]:
            nxt=[[w for w in o if (v&w).bit_count()<=2] for o in rest]
            if dfs(nxt,chosen+[v]):return True
        return dfs(rest,chosen)
    if sum(bool(x) for x in opts)>=target:dfs(opts,[])
    return len(intact)+len(best),len(intact)+sum(bool(x) for x in opts),intact+best,nodes

def main():
    oo=build(); print('valid cyclic 19 orbits',len(oo),flush=True)
    rng=random.Random(20261224); start=time.monotonic(); top=0;upper=0;count=0;seen=set()
    # Enumerate random but distinct 4-orbit packings; every base is exactly validated.
    for j in range(500000):
        inds=[];mask=0
        ids=list(range(len(oo)));rng.shuffle(ids)
        for i in ids:
            if not oo[i][0]&mask:inds.append(i);mask|=oo[i][0]
            if len(inds)==4:break
        if len(inds)<4:continue
        key=tuple(sorted(inds))
        if key in seen:continue
        seen.add(key);base=[b for i in key for b in oo[i][1]]
        assert len(base)==76 and all((a&b).bit_count()<=2 for a,b in itertools.combinations(base,2))
        v,u,bs,nodes=contract(base);count+=1
        if u>upper:upper=u;print('optimistic bound',u,'at base',count, 'groups',key,flush=True)
        if v>top:
            top=v;print('best',v,'upper',u,'nodes',nodes, 'at',count,'groups',key,flush=True)
        if v>=70:
            assert len(bs)==v and all(b.bit_count()==5 and b<1<<18 for b in bs) and all((a&b).bit_count()<=2 for a,b in itertools.combinations(bs,2))
            open('contract-candidate.txt','w').write(''.join(format(b,'018b')+'\n' for b in bs));break
        if time.monotonic()-start>90:break
    print('done',count,'upper',upper,'best',top,'sec',time.monotonic()-start,flush=True)
if __name__=='__main__':main()
