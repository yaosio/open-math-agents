"""Independent exact replay of small Vega base continuum certificates.
No scipy imports; adjacency, maximal independent sets and branches reconstructed
from the defining edge list. Arithmetic strictly rational.
"""
import json,sys,itertools
from pathlib import Path
from fractions import Fraction as F

def case(k,mu,nu):
    V=list(range(3*k-1))
    if nu:V.remove(2*k-1)
    V+=list('abcuvwx')+([] if mu else ['y'])
    q=len(V);idx={v:i for i,v in enumerate(V)}
    edges=set()
    def edge(a,b):
        if a in idx and b in idx: edges.add(tuple(sorted((idx[a],idx[b]))))
    for i in range(3*k-1):
        for d in range(k,2*k):edge(i,(i+d)%(3*k-1))
    hexagon='avcubw'
    for i in range(6):edge(hexagon[i],hexagon[(i+1)%6])
    for i in range(3*k-1):
        edge(i,'abc'[i//k]);edge(i,'uvw'[i//k])
    for a in 'abc':edge('x',a)
    for a in 'uvw':edge('y',a)
    edge('x','y')
    E=[0]*q
    for a,b in edges:
        E[a]|=1<<b;E[b]|=1<<a
    assert all(not(E[a]&E[b]) for a,b in edges)
    full=(1<<q)-1;inds=set()
    def enumer(S,P,dom):
        if not P:
            if dom==full:inds.add(S)
            return
        b=P&-P;i=b.bit_length()-1
        enumer(S,P^b,dom)
        enumer(S|b,P&~(E[i]|b),dom|E[i]|b)
    enumer(0,full,0)
    I=sorted(inds)
    def row(mask,sgn=1):return tuple(sgn*((mask>>i)&1) for i in range(q))
    base=[(row(e,-1),-F(1,3)) for e in E]+[(row(i),F(99,200)) for i in I]
    pairs=sorted({(a&b,a|b) for a,b in itertools.combinations(I,2) if a&b})
    return q,base,pairs,row

def verify(path):
    a=json.loads(path.read_text());k,mu,nu=a['k'],a['mu'],a['nu']
    q,base,pairs,row=case(k,mu,nu);nodes=leaves=0
    min_gap=None
    def rec(t,more):
        nonlocal nodes,leaves,min_gap
        nodes+=1
        if 'cert' in t:
            assert set(t)=={'cert'}
            c=t['cert'];rows=base+more
            ys=[(i,F(num,den)) for i,num,den in c['y']]
            assert len(set(i for i,_ in ys))==len(ys)
            assert all(0<=i<len(rows) and y>=0 for i,y in ys)
            value=F(*c['t']);gg=F(*c['gap'])
            assert all(sum(y*rows[i][0][j] for i,y in ys)+value>=0 for j in range(q))
            gap=sum(y*rows[i][1] for i,y in ys)+value
            assert gap==gg and gap<0
            min_gap=-gap if min_gap is None else min(min_gap,-gap)
            leaves+=1;return
        assert set(t)=={'branch','left','right'}
        i=t['branch'];assert 0<=i<len(pairs)
        s,u=pairs[i]
        rec(t['left'],more+[(row(s),F(63,500))])
        rec(t['right'],more+[(row(u),F(1,2))])
    rec(a['tree'],[])
    assert nodes==a['nodes'] and leaves==a['leaves']
    return (k,mu,nu,nodes,leaves,str(min_gap))

if __name__=='__main__':
    files=sorted(Path(sys.argv[1]).glob('vega-*.json'))
    assert len(files)==28
    assert {tuple(json.loads(p.read_text())[f] for f in ('k','mu','nu')) for p in files} == set(itertools.product(range(2,9),[0,1],[0,1]))
    passed=[]
    for p in files:
        x=verify(p);passed.append(x);print('PASS',*x,flush=True)
    print('verified',len(passed),'bases;',sum(x[3] for x in passed),'nodes;',sum(x[4] for x in passed),'leaves')
