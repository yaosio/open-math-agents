"""Exact F2 relaxation of one-of-each-label and vertex conservation.
Row reduction yields contradictions, forced edge bits, and equality/complement
classes of edges. These consequences are necessary even for integer Euler cycles.
"""
import sys,time,json
from dbflow_hall import *
def parity(V,E,k,n,full=True):
    M=len(E);rhs=1<<M;eq=[rhs]*(k**n)+[0]*len(V)
    for i,(a,b,l,z)in enumerate(E):
        bit=1<<i;eq[l]^=bit;eq[k**n+a]^=bit;eq[k**n+b]^=bit
    # eliminate by smallest variable, preserving rhs in highest bit
    piv={}
    for row in eq:
        while row and row!=rhs:
            p=(row&-row).bit_length()-1
            if p not in piv:piv[p]=row;break
            row^=piv[p]
        if row==rhs:return None,'parity-contradiction',len(piv)
    if not full:return [],'ok',len(piv)
    # back substitution as functions of free variables
    sol=[(1<<i)for i in range(M)]
    for p,row in sorted(piv.items(),reverse=True):
        rem=row^(1<<p);val=rem&rhs;rem^=val
        while rem:
            bit=rem&-rem;rem^=bit;val^=sol[bit.bit_length()-1]
        sol[p]=val
    forced=[];groups={};eqs=[]
    for i,r in enumerate(sol):
        a=r&~rhs;sgn=bool(r&rhs)
        if a==0:forced.append((i,sgn))
        elif a in groups:
            j,s=groups[a];eqs.append((i,j,sgn!=s))
        else:groups[a]=(i,sgn)
    return (forced,eqs),'ok',len(piv)

if __name__=='__main__':
    k=int(sys.argv[1]);n=3;limit=int(sys.argv[2])
    R=json.load(open(f'dbflow-box-rank-{k}.json'));st=time.perf_counter()
    for cnt,c,orb in R[:limit]:
        V,E=graph(k,n,classdata(k,n,c));pr,r,_=prune(V,E,k,n)
        if pr is None:print(c,r,flush=True);continue
        V,E=pr;out,r,rank=parity(V,E,k,n)
        print(c,r,len(V),len(E),rank,len(out[0])if out else 0,len(out[1])if out else 0,round(time.perf_counter()-st,3),flush=True)
