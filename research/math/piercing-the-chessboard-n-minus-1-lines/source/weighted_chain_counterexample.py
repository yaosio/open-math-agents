from band_suffix_certificate import csp
from residual_packing import residual,comparable,forbidden
from itertools import combinations,product
n=12;L=[(32,20,221),(32,15,108),(32,14,-39)]
A=residual(n,L)
W=[(i,i+5) for i in range(7)]
assert set(W)<=A and csp(W,A-set(W),maxnodes=100000)[0] is False
B={}
def put(V,w):
    lo=(min(x for x,y in V),min(y for x,y in V));hi=(max(x for x,y in V),max(y for x,y in V))
    B.setdefault(hi,set()).add((lo,w))
for a,b,c in combinations(A,3):
    if any(comparable(x,y) for x,y in combinations((a,b,c),2)):continue
    if forbidden((a,b,c)):put((a,b,c),2)
H=[(0,2),(2,3),(3,4),(1,0),(4,0),(5,1),(6,2)]
matches=0
for sw,rev,a,b in product(range(2),range(2),range(1,n),range(1,n)):
    V=[(a*x,b*y) if not sw else (a*y,b*x) for x,y in H];X=max(x for x,y in V);Y=max(y for x,y in V)
    if rev:V=[(X-x,Y-y) for x,y in V]
    for u,v in product(range(n-X),range(n-Y)):
        Z={(x+u,y+v) for x,y in V}
        if Z<=A:matches+=1;put(Z,4)
D=[[0]*(n+1) for _ in range(n+1)]
for x,y in product(range(n),repeat=2):
    D[x+1][y+1]=max(D[x][y+1],D[x+1][y],D[x][y]+((x,y) in A),max((D[u][v]+w for (u,v),w in B.get((x,y),())),default=0))
assert (len(A),matches,sum(map(len,B.values())),D[-1][-1])==(90,18,1496,7)
C={(0,5),(1,6),(2,1),(2,7),(4,2),(4,5),(4,7)}
R={(5,8),(6,9),(7,10),(8,11)}
anchors=[(0,5),(1,6),(2,7)]
assert C|R<=A and csp(anchors,C-set(anchors),maxnodes=100000)[0] is False
assert all(x<u and y<v for x,y in C for u,v in R)
print("90 uncovered points; original weighted templates give7; different core + separated chain gives8.")
