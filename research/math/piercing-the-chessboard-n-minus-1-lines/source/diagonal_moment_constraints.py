"""Global opposite-family constraints from sorted snapped diagonal traces.
For p descending lines crossing the central square, real a_i(d)=lambda_i*d+c_i,
|lambda_i|<=1, |c_i|<N-1. Every uncovered ascending-diagonal point must
be one of p snapped values, with |snap-real|<1. Top-j sums of real values
are convex in d, j-Lipschitz, and concave in j; top-p is affine.
These conditions are necessary, not a complete cover characterization.
"""
import math,itertools,re,sys
from fractions import Fraction as F

def layers(U,n):
    N=n-1
    return {d:sorted(x+y-N for x,y in U if x-y==d) for d in range(-N,N+1)}
def bounds(A,p,B,j):
    """Bounds for top j sum among p snapped positions including A.
    B is a symmetric global integer bound of the correct parity."""
    if len(A)>p:raise ValueError('diagonal already has too many mandatory points')
    q=p-len(A)
    lo=sum(sorted(A+[-B]*q,reverse=True)[:j])
    hi=sum(sorted(A+[ B]*q,reverse=True)[:j])
    return lo-j,hi+j # strict interval for real top-j sum
def convex_test(X,j):
    """Exact chord obstruction; strict bounds for j>0."""
    for a,b,c in itertools.combinations(sorted(X),3):
        # lower at b must be strictly below interpolated upper endpoints.
        if X[b][0]*(c-a)>=X[a][1]*(c-b)+X[c][1]*(b-a):
            return ('convex',j,a,b,c,X[a],X[b],X[c])
    return None
def quick(U,n,p,central=True):
    A=layers(U,n);N=n-1
    for d,L in A.items():
        if len(L)>p:return ('chain',d,len(L))
    for j in range(1,p+1):
        Y={};Z={}
        for d,L in A.items():
            # Generic central-crossing |c|<N-1 ⇒ |snap a|<N+|d|;
            # snapped a parity N+d: bound N+|d|-2. For very small n
            # the outer bound still positive here.
            B=N+abs(d)-2 if central else N+abs(d)+2
            assert all(abs(v)<=B or not central for v in L),(d,L,B)
            Y[d]=bounds(L,p,B,j)
            Z[d]=bounds([-v for v in L],p,B,j)
        bad=convex_test(Y,j) or convex_test(Z,j)
        if bad:return bad
    return None

def lp(U,n,p,central=True):
    """Float LP exploratory feasibility; no proof claim without exact dual."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    N=n-1;D=2*N+1;J=p+1
    A=layers(U,n)
    if any(len(L)>p for L in A.values()):return 'chain',None
    l=[]
    for d in range(-N,N+1):
        B=N+abs(d)-2 if central else N+abs(d)+2
        l.append((0,0))
        for j in range(1,p+1):l.append(bounds(A[d],p,B,j))
    ii=[];jj=[];vv=[];rhs=[];eqi=[];eqj=[];eqv=[];eqrhs=[]
    def idx(d,j):return d*J+j
    def row(t,b,eq=False):
        X,Y,V,R=(eqi,eqj,eqv,eqrhs) if eq else (ii,jj,vv,rhs)
        for q,a in t:X.append(len(R));Y.append(q);V.append(a)
        R.append(b)
    for d in range(D):
        for j in range(1,J):
            # slope in j decreases (sorted real intersections).
            if j<p:row([(idx(d,j-1),1),(idx(d,j),-2),(idx(d,j+1),1)],0)
            # Each next order statistic within central-crossing bound.
            B=N-1+abs(d-N) if central else N+abs(d-N)+2
            row([(idx(d,j),1),(idx(d,j-1),-1)],B)
            row([(idx(d,j),-1),(idx(d,j-1),1)],B)
            if d>0:
                row([(idx(d,j),1),(idx(d-1,j),-1)],j)
                row([(idx(d,j),-1),(idx(d-1,j),1)],j)
            if 0<d<D-1:
                # Top j sums convex in d.
                row([(idx(d-1,j),-1),(idx(d,j),2),(idx(d+1,j),-1)],0,eq=j==p)
    X=coo_matrix((vv,(ii,jj)),shape=(len(rhs),D*J)).tocsr()
    Y=coo_matrix((eqv,(eqi,eqj)),shape=(len(eqrhs),D*J)).tocsr()
    res=linprog(np.zeros(D*J),A_ub=X,b_ub=rhs,A_eq=Y,b_eq=eqrhs,bounds=l,method='highs')
    return res.message,res
if __name__=='__main__':
    file=sys.argv[1];s=open(file).read()
    m=re.search(r'RANK-TEST SURVIVOR actual traces (\d+) (\d+) (\[[0-9, ]+\])',s)
    import ast
    n,k=map(int,m.groups()[:2]);F0=ast.literal_eval(m.group(3));M=0
    for a in F0:M|=a
    U=[(x,y) for y in range(n) for x in range(n) if not M>>(y*n+x)&1]
    p=n-2-k
    # central bound valid for a minimal hypothetical counterexample.
    # If mandatory points lie outside this bound at extreme diagonal,
    # that alone rules out this configuration.
    print('n,k,p',n,k,p,'layer lengths',[(d,len(L)) for d,L in layers(U,n).items()],flush=True)
    try:print('quick',quick(U,n,p),flush=True)
    except AssertionError as e:print('central-crossing bound obstacle',e,flush=True)
    print('LP',lp(U,n,p)[0],flush=True)
