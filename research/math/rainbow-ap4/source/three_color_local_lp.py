import numpy as np
from scipy.optimize import linprog
from itertools import combinations
from collections import Counter
from time import perf_counter

def run(n):
    aps=[[] for _ in range(n)]
    for d in range(1,n):
        for i in range(n-3*d):
            aps[i+3*d].append((i,i+d,i+2*d))
    pats=[]
    def dfs(a):
        i=len(a)
        if i==n:
            if a<=a[::-1] and a<=tuple(1-x if x<2 else 2 for x in a): pats.append(a)
            return
        for c in range(3):
            if any(sorted((a[x],a[y],a[z],c))==[0,1,2,2] for x,y,z in aps[i]): continue
            dfs(a+(c,))
    dfs(())
    print(n,'patterns',len(pats),flush=True)
    # pair marginals aggregated by distance, position symmetry and color swap
    paircats={(0,0):0,(1,1):0,(0,1):1,(0,2):2,(1,2):2,(2,2):3}
    rows=[]
    for p in pats:
        a=np.zeros((n-1,4))
        for i,j in combinations(range(n),2): a[j-i-1,paircats[tuple(sorted((p[i],p[j])))]]+=1
        rows.append(a.ravel())
    A=np.array(rows).T
    rhs=np.concatenate([np.array([1/8,1/8,1/2,1/4])*(n-d) for d in range(1,n)])
    r=linprog(np.zeros(len(pats)), A_eq=A,b_eq=rhs, bounds=(0,None),method='highs')
    print('LP',r.message,flush=True)
    if not r.success:
        # Farkas separation with bounded coefficients
        s=linprog(rhs,A_ub=-A.T,b_ub=np.zeros(len(pats)),bounds=(-1,1),method='highs')
        print('Farkas',s.fun,'coeffs',s.x,'min',np.min(s.x@A),flush=True)
for n in (6,8,10,12,14):run(n)
