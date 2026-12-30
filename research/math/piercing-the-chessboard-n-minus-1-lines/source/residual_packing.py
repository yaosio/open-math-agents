"""Exact certificates for uncovered cells of an ascending trace family.

If positive integer cell weights total W and every descending line has
weight <= c, p such lines cannot cover all cells when W > p*c. The
capacity-2 unit-weight special case needs only a determinant/pair check
for each triple, so no solver or trace catalog is necessary for replay.
"""
from itertools import combinations
from math import gcd
from functools import reduce
def comparable(a,b):return (a[0]-b[0])*(a[1]-b[1])>0
def forbidden(T):
    if any(comparable(a,b) for a,b in combinations(T,2)):return True
    a,b,c=T
    D=max(abs(x-u)+abs(y-v) for (x,y),(u,v) in combinations(T,2))
    det=abs((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]))
    return det>=D
def verify_two(P):
    assert len(set(P))==len(P)
    assert all(forbidden(T) for T in combinations(P,3))
    return (len(P)+1)//2
def residual(n,L):
    # A line through no grid corner: 2*d*y-2*m*x is even.
    assert all((B-(d+m))%2 for d,m,B in L)
    return {(x,y) for x in range(n) for y in range(n) if all(abs(2*d*y-2*m*x-B)>d+m for d,m,B in L)}
def sample():
    n=12;L=[(32,20,221),(32,15,108),(32,14,-39)]
    P=[(4,0),(1,1),(7,1),(8,2),(0,5),(9,5),(2,6),(3,7),(4,8),(10,8),(5,9),(11,9),(6,10),(7,11),(10,11)]
    assert set(P)<=residual(n,L)
    assert verify_two(P)==8
    print("15 unpierced cells; 455 forbidden triples; >=8 descending lines required.")
def sample19():
    import re,ast
    from pathlib import Path
    data=Path(__file__).parent/'data/reference-n19-k6/adversarial-chain-n19-k6.log'
    if not data.exists():data=Path(__file__).parent.parent/'scratch-cache/adversarial-chain-n19-k6.log'
    m=re.search(r'RANK-TEST SURVIVOR actual traces (\d+) (\d+) (\[[0-9, ]+\])',data.read_text())
    n,k=map(int,m.groups()[:2]);mask=reduce(int.__or__,ast.literal_eval(m.group(3)),0)
    P=[(0,5),(1,3),(1,7),(2,8),(2,11),(3,12),(4,13),(5,14),(6,15),(7,16),(8,17),(9,18),(10,0),(11,1),(12,2),(13,3),(14,4),(15,5),(16,6),(16,9),(17,10),(17,12),(18,13),(18,15)]
    assert n==19 and k==6 and all(not mask>>(n*y+x)&1 for x,y in P)
    assert verify_two(P)==12
    print("24 unpierced cells; 2024 forbidden triples; >=12 descending lines required.")
def catalog(U,n):
    from affine_traces import traces
    from monotone_chain_obstruction import ascending
    V=sorted(set(U))
    M=set(sum(1<<i for i,(x,y) in enumerate(V) if m>>((n-1-y)*n+x)&1) for m in traces(n)[0] if ascending(m,n))
    maximal=[]
    for m in sorted(M,key=int.bit_count,reverse=True):
        if m and not any(m&~q==0 for q in maximal):maximal.append(m)
    return V,maximal
def find(U,n,p,seconds=20):
    import scipy.optimize as so
    import numpy as np
    from scipy.sparse import csr_matrix
    V,M=catalog(U,n)
    row=[];col=[]
    for j,m in enumerate(M):
        while m:
            b=m&-m;m-=b;row.append(j);col.append(b.bit_length()-1)
    A=csr_matrix((np.ones(len(row)),(row,col)),shape=(len(M),len(V)))
    r=so.linprog(-np.ones(len(V)),A_ub=A,b_ub=np.ones(len(M)),bounds=(0,None),method='highs')
    print("points",len(V),"maximal catalog",len(M),"fractional packing",(-r.fun if r.success else r.message),flush=True)
    if r.success:
        for d in range(1,100):
            for s in (np.floor,np.rint,np.ceil):
                w=s(d*r.x+1e-9).astype(np.int64)
                c=max(sum(int(w[i]) for i in range(len(V)) if m>>i&1) for m in M);t=int(sum(w))
                if t>p*c:
                    print("verified integer packing",t,c,[(v,int(a)) for v,a in zip(V,w) if a],flush=True)
                    break
            else:continue
            break
    r=so.milp(-np.ones(len(V)),integrality=np.ones(len(V)),bounds=so.Bounds(np.zeros(len(V)),np.ones(len(V))),constraints=so.LinearConstraint(A,-np.inf,2),options={"time_limit":seconds})
    print("capacity2",r.message,r.fun,flush=True)
    if r.x is not None:
        P=[v for v,x in zip(V,r.x) if x>.5]
        print("verified capacity2 packing",len(P),verify_two(P),P,flush=True)
if __name__=='__main__':
    import sys,re,ast
    sample();sample19()
    if len(sys.argv)>1:
        s=open(sys.argv[1]).read();m=re.search(r'RANK-TEST SURVIVOR actual traces (\d+) (\d+) (\[[0-9, ]+\])',s)
        n,k=map(int,m.groups()[:2]);mask=reduce(int.__or__,ast.literal_eval(m.group(3)),0)
        U={(x,y) for y in range(n) for x in range(n) if not mask>>(y*n+x)&1}
        find(U,n,n-k-2)
