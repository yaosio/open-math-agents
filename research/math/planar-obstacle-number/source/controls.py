from faces import Arrangement
from fractions import Fraction as F
from itertools import combinations
from random import Random
from time import perf_counter

def orient(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def perturbed_hubs(n):
    # hub pair and n middle points, perturb their x coordinates so no triple collinear.
    P=[(F(0),F(0)),(F(2),F(0))]
    for i in range(1,n+1):
        j=0
        while True:
            p=(F(1)+F(j,100*n*n),F(i))
            if all(orient(x,y,p) for x,y in combinations(P,2)):break
            j+=1
        P.append(p)
    return P,[(i,j) for i in (0,1) for j in range(2,n+2)]
for n in (3,8,20,40):
    P,E=perturbed_hubs(n);t=perf_counter();g=Arrangement(P,E);I=g.incidence()
    masks=[I[i,i+1] for i in range(2,n+1)]
    assert all(len(x)==1 and g.outer not in x for x in masks)
    assert len(set().union(*masks))==n-1
    print('K2,n fixed dual-like drawing',n,'faces',len(g.cycles),'disjoint nonedge face sets',n-1,'seconds',perf_counter()-t)
# convex same graph: hubs adjacent in cyclic order, rest same order; outside blocks all.
for n in (3,8,20):
    P=[(i,i*i) for i in range(n+2)]
    E=[(i,j) for i in (0,1) for j in range(2,n+2)]
    t=perf_counter();g=Arrangement(P,E);I=g.incidence();assert all(g.outer in x for x in I.values())
    print('K2,n convex alternative',n,'faces',len(g.cycles),'one outside face covers all',len(I),'seconds',perf_counter()-t)
