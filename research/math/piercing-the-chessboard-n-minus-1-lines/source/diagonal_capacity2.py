"""Exact capacity-two packing on three consecutive x-y diagonals.
Forbidden triples across all three levels are the complement of directed
2-edge paths in the grid. Within any one level no descending line can
pierce two different cells. Hence max packing = |V| - min vertex cut.
"""
from collections import deque
from residual_packing import residual,verify_two
def packing(U,d):
    V={v for v in U if d-1<=v[0]-v[1]<=d+1}
    s='source';t='sink';G={s:{},t:{}}
    def edge(a,b,c):
        G.setdefault(a,{})[b]=c;G.setdefault(b,{})[a]=0
    inf=len(V)+1
    for v in V:
        edge((v,0),(v,1),1);q=v[0]-v[1]
        if q==d-1:edge(s,(v,0),inf)
        if q==d+1:edge((v,1),t,inf)
        if q<d+1:
            for w in [(v[0]+1,v[1]),(v[0],v[1]-1)]:
                if w in V:edge((v,1),(w,0),inf)
    f=0
    while True:
        par={s:None};Q=deque([s])
        while Q:
            a=Q.popleft()
            for b,c in G[a].items():
                if c and b not in par:par[b]=a;Q.append(b)
        if t not in par:break
        a=t;b=t;m=inf
        while par[a] is not None:
            m=min(m,G[par[a]][a]);a=par[a]
        a=t
        while par[a] is not None:
            b=par[a];G[b][a]-=m;G[a][b]+=m;a=b
        f+=m
    P=V-{v for v in V if (v,0) in par and (v,1) not in par}
    assert len(P)==len(V)-f
    verify_two(list(P))
    return sorted(P)
def best(U,n):
    return max(((len(P),d,P) for d in range(-n+2,n-1) for P in [packing(U,d)]),key=lambda a:a[0])
if __name__=='__main__':
    import re,ast
    U=residual(12,[(32,20,221),(32,15,108),(32,14,-39)])
    print('n12',best(U,12))
    s=open('../scratch-cache/adversarial-chain-n19-k6.log').read();r=re.search(r'RANK-TEST SURVIVOR actual traces (\d+) (\d+) (\[[0-9, ]+\])',s);n,k=map(int,r.groups()[:2]);m=0
    for x in ast.literal_eval(r.group(3)):m|=x
    U={(x,y) for x in range(n) for y in range(n) if not m>>(n*y+x)&1}
    print('n19',best(U,n))
