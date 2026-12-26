"""Sufficient exact all-parameter family containment.
Map target pump parameters to nonnegative integral affine functions of
source parameters. This proves orbit inclusion (not just overlap) and
allows previously connected families to be reused without another path.
A negative answer is conservative, especially for underdetermined maps.
"""
from affine_orbit_conflict import signature,rref,gap
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
@lru_cache(maxsize=250000)
def fit(A,b):
    # Solve A*x=b with x a nonnegative integer vector. A sparse basic
    # solution is sufficient; an absent witness does not prove infeasibility.
    if not A or not A[0]:return () if not any(b) else None
    d=len(A[0]);M,p=rref(A,b)
    if M is None:return None
    rank=len(p)
    if rank==0:return (0,)*d
    for J in combinations(range(d),rank):
        X,Q=rref(tuple(tuple(row[j] for j in J) for row in A),b)
        if X is None or len(Q)!=rank:continue
        if all(row[-1]>=0 and row[-1].denominator==1 for row in X):
            x=[0]*d
            for j,row in zip(J,X):x[j]=int(row[-1])
            assert all(sum(a*t for a,t in zip(row,x))==v for row,v in zip(A,b))
            return tuple(x)
    return None
@lru_cache(maxsize=250000)
def contains(S,T):
    a,A=signature(S);b,B=signature(T)
    if a!=b:return False
    for U in A:
        for V in B:
            C=tuple(tuple(v[1:]) for v in V)
            rhs=tuple(u[0]-v[0] for u,v in zip(U,V))
            if fit(C,rhs) is None:continue
            if all(fit(C,tuple(u[j] for u in U))is not None for j in range(1,len(U[0]))):return True
    return False
class Inclusion:
    def __init__(self):self.I=defaultdict(list)
    def add(self,S,colored=False):self.I[(signature(S)[0],gap(S) if colored else None)].append(S)
    def find(self,S,colored=False):return next((T for T in self.I[(signature(S)[0],gap(S) if colored else None)] if contains(S,T)),None)
def cv(s):return tuple((a,l,tuple(P))for a,l,P in s)
def main():
    import json, time
    from collections import Counter
    t=time.monotonic();I=Inclusion();C=Counter()
    for f in ('collision-source-exception-residue-attached.json','nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json'):
        L=json.load(open(f))
        for path in L:I.add(cv(path[0]))
    for f in ('collision-source-exception-residue-unresolved.json','nohead-symbolic-halo-unresolved.json'):
        S={cv(s)for s in json.load(open(f))};U=[];A=[]
        for s in sorted(S):
            T=I.find(s)
            if T is None:U.append(s)
            else:A.append((s,T))
        print(f,len(S),'reuse',len(A),'remaining',len(U),'seconds',round(time.monotonic()-t,3),flush=True)
        json.dump(A,open(f.replace('unresolved','reuse-attached'),'w'),separators=(',',':'))
        json.dump(U,open(f.replace('unresolved','reuse-unresolved'),'w'),separators=(',',':'))
if __name__=='__main__':main()
