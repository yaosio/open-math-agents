"""Exploratory LP using globally proved exact overlap-corrected charge cuts
on full board and translated subboards. Ordinary cell LP is baseline.
All integer incidence and W coefficients exact. Floating LP bounds exploratory;
rational exact dual check can certify any strict integer lower bound.
"""
from functools import lru_cache
from maximal_traces import maximal
from scipy.sparse import coo_matrix, vstack
from scipy.optimize import linprog
import numpy as np
import sys

@lru_cache(None)
def charge(k,mask):
    if not mask:return 0
    N=k-1
    cells=[];M=mask
    while M:
        b=M&-M;M-=b;y,x=divmod(b.bit_length()-1,k);cells.append((x,y))
    side=[sum(x==0 for x,y in cells),sum(x==N for x,y in cells),
          sum(y==0 for x,y in cells),sum(y==N for x,y in cells)]
    b=sum(x in (0,N) or y in (0,N) for x,y in cells)
    R=sum(max(0,t-2) for t in side)
    x0=min(x for x,y in cells);x1=max(x for x,y in cells)
    ymin=min(y for x,y in cells);ymax=max(y for x,y in cells)
    if x0==x1 or ymin==ymax: signs=(-1,1)
    else:signs=(1,) if max(y for x,y in cells if x==x1)>min(y for x,y in cells if x==x0) else (-1,)
    S=0
    for sign in signs:
        count=0
        for y in range(k):
            for x in range(k):
                if x not in (0,N) and y not in (0,N):continue
                if mask>>(k*y+x)&1:continue
                for step in (-1,1):
                    u=x+step;v=y+step*sign
                    if 0<u<N and 0<v<N and mask>>(k*v+u)&1:
                        count+=1;break
        S=max(S,count)
    return 2*b+S-R

def main(n,maxk):
    _,ms=maximal(n);V=len(ms)
    row=[];col=[];data=[];rhs=[1]*(n*n)
    for i,m in enumerate(ms):
        x=m
        while x:
            b=x&-x;x-=b;row.append(b.bit_length()-1);col.append(i);data.append(1)
    B=coo_matrix((data,(row,col)),shape=(n*n,V)).tocsc()
    costs=np.ones(V)
    def optimize(A,rhs):
        res=linprog(costs,A_ub=-A,b_ub=-np.array(rhs),bounds=(0,None),method='highs')
        print('LP bound',res.fun,'rows',len(rhs),'nnz',A.nnz,flush=True)
        if res.success:
            # Convert nonnegative dual to rational feasible using uniform scaling.
            z=[max(0,int(round(float(v)*10**6))) for v in -res.ineqlin.marginals]
            slack=max(sum(int(A.data[j])*z[int(A.indices[j])] for j in range(A.indptr[i],A.indptr[i+1])) for i in range(V))
            num=sum(int(r)*u for r,u in zip(rhs,z))
            print('exact dual bound',num,'/',slack,'=',num/slack,flush=True)
        return res
    optimize(B,rhs)
    row=[];col=[];data=[];rc=[]
    sizes=list(range(3,min(maxk,n)+1))
    if n not in sizes:sizes.append(n)
    for k in sizes:
        for dx in range(n-k+1):
            for dy in range(n-k+1):
                rid=len(rc);rc.append(8*(k-1))
                shift=[(dy+y)*n+dx for y in range(k)]
                strip=(1<<k)-1
                for i,m in enumerate(ms):
                    local=sum(((m>>t)&strip)<<(k*y) for y,t in enumerate(shift))
                    if local:
                        w=charge(k,local)
                        if w:row.append(rid);col.append(i);data.append(w)
        print('k',k,'rows',len(rc),'entries',len(data),'memo',charge.cache_info(),flush=True)
    A=vstack([B,coo_matrix((data,(row,col)),shape=(len(rc),V))],format='csc')
    optimize(A,rhs+rc)
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]))
