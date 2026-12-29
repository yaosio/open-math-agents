import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from itertools import combinations,product
from math import gcd

def run(n):
    aps=[[] for _ in range(n)]
    for d in range(1,n):
        for i in range(n-3*d):aps[i+3*d].append((i,i+d,i+2*d))
    pats=[]
    def dfs(a):
        i=len(a)
        if i==n:
            if a<=a[::-1] and a<=tuple(1-x if x<2 else 2 for x in a):pats.append(a)
            return
        for c in range(3):
            if any(sorted((a[x],a[y],a[z],c))==[0,1,2,2] for x,y,z in aps[i]):continue
            dfs(a+(c,))
    dfs(())
    print(n,'patterns',len(pats),flush=True)
    S=np.array(pats,dtype=np.uint8).T
    S=np.concatenate((S,S[::-1],np.where(S==2,2,1-S),np.where(S[::-1]==2,2,1-S[::-1])),axis=1)
    rows=[];rhs=[]
    # exact uniform pair marginal across each point pair
    for i,j in combinations(range(n),2):
        for cat,target in zip((0,1,2,3),(1/8,1/8,1/2,1/4)):
            a,b=S[i],S[j]
            code=np.where((a==2)&(b==2),3,np.where((a==2)|(b==2),2,np.where(a==b,0,1)))
            rows.append(((code==cat).reshape(4,-1).sum(0,dtype=np.int8)));rhs.append(4*target)
    for k in (3,4):
        groups={}
        for ix in combinations(range(n),k):
            a=ix[0];g=0
            for x in ix:g=gcd(g,x-a)
            key=tuple((x-a)//g for x in ix)
            groups.setdefault(key,[]).append(ix)
        for key,G in groups.items():
            if len(G)<2:continue
            # law of each tuple equal to representative. A/B symmetry reduces patterns
            def codes(ix):
                v=sum(S[i].astype(np.int16)*3**j for j,i in enumerate(ix))
                z=sum(np.where(S[i]==2,2,1-S[i]).astype(np.int16)*3**j for j,i in enumerate(ix))
                return np.minimum(v,z)
            a=codes(G[0])
            for ix in G[1:]:
                b=codes(ix)
                for u in np.union1d(a,b):
                    row=(b==u).reshape(4,-1).sum(0,dtype=np.int8)-(a==u).reshape(4,-1).sum(0,dtype=np.int8)
                    if np.any(row):rows.append(row);rhs.append(0)
    A=csr_matrix(np.array(rows,dtype=np.int8));del rows
    print('constraints',A.shape,'nnz',A.nnz,flush=True)
    r=linprog(np.zeros(len(pats)), A_eq=A,b_eq=np.array(rhs),bounds=(0,None),method='highs',options={'time_limit':60})
    print(r.message,flush=True)
for n in (8,10):run(n)
