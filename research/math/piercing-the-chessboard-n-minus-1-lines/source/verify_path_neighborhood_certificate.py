"""No LP/SAT library: exact replay of nonnegative integral weighted certificates."""
import json,sys
from pathlib import Path
from relaxed_path_neighborhood import traces_AS,transform,n,ROOT
P0=json.loads((ROOT/'source/data/alkauskas-figure2-derived-paths.json').read_text())
S=traces_AS();T={'AS':S,'DS':{transform(m,False,True) for m in S},'DT':{transform(m,True,True) for m in S}}
P=[sum(1<<(n*y+x) for x,y in cells) for typ,cells in P0]
assert len(P)==17 and sum(len(cells) for typ,cells in P0)>=n*n
union=0
for p in P:union|=p
assert union==(1<<(n*n))-1
for k in map(int,sys.argv[1:]):
    q=json.loads((ROOT/f'source/data/path-neighborhood-certificate-k{k}.json').read_text())
    assert q['k']==k
    w=q['weights'];assert len(w)==n*n and all(0<=v<=q['scale'] for v in w)
    def value(m):
        ans=0
        while m:
            b=m&-m;m-=b;ans+=w[b.bit_length()-1]
        return ans
    maxima=[]
    for i,(typ,cells) in enumerate(P0):
        u=0
        for j,A in enumerate(P):
            if j!=i:u|=A
        priv=P[i]&~u
        def rank(x):
            return ((P[i]&~x).bit_count()*2+(priv&~x).bit_count()*4+(x&~P[i]).bit_count(),-(x&P[i]).bit_count(),x)
        opts=sorted(T[typ],key=rank)[:k]
        maxima.append(max(value(m) for m in opts))
    assert maxima==q['maxima']
    gap=sum(w)-sum(maxima)
    assert gap==q['gap'] and gap>0
    print('k',k,'exact gap',gap,'scale',q['scale'],'at least',(gap+q['scale']-1)//q['scale'],'holes')
