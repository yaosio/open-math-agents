from math import comb, isqrt
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

# Affine-augmented evaluation code: symmetric weights, dimension 11.
# x_w counts 1023 nontrivial linear characters with abs W=w.
def kraw(n,j,k):
    return sum((-1)**i * comb(k,i) * comb(n-k,j-i)
               for i in range(max(0,j-(n-k)),min(j,k)+1))

def solve(n, parity=None):
    E=comb(n,2)-1023
    W=[w for w in range(n%2,n,2) if n-2-2*E<=w*w<=n-2+2*E]
    js=list(range(4,12,2)); m=len(W)
    eq=[([1]*m,1023),([w*w for w in W],1024*n-n*n)]
    if n%2==0:
        if parity==0:
            eq.append(([int(w%4==(n%4)) for w in W],1023))
        else:
            eq.append(([int(w%4==(n%4)) for w in W],511))
    rows=[r+[0]*len(js) for r,_ in eq]; vals=[v for _,v in eq]
    for i,j in enumerate(js):
        rows.append([kraw(n,j,(n-w)//2) for w in W]+[-1024*(i==h) for h in range(len(js))])
        vals.append(-comb(n,j))
    # t maximum is sqrt(E+1); since each covered syndrome has m>=1,
    # sum C(m,2) <= (max m)/2 * sum excess.
    lower=(E+2)//3 # B4>=E/3.
    upper=isqrt(E+1)*E//6
    lo=np.zeros(m+len(js)); hi=np.full(m+len(js),np.inf)
    lo[m]=lower; hi[m]=upper
    c=np.zeros(m+len(js)); c[m]=1
    a=np.array(rows,dtype=float); b=np.array(vals,dtype=float); scale=np.maximum(1,abs(a).max(axis=1))
    other=[j for j in range(12,n+1,2)]
    ineq=np.array([[kraw(n,j,(n-w)//2) for w in W]+[0]*len(js) for j in other],float)
    const=np.array([comb(n,j) for j in other],float)
    sc=np.maximum(1, np.max(abs(ineq),axis=1))
    res=milp(c, integrality=np.ones_like(c), bounds=Bounds(lo,hi),
             constraints=[LinearConstraint(a/scale[:,None],b/scale,b/scale),LinearConstraint(ineq/sc[:,None],-const/sc,np.inf)],
             options={'time_limit':2.0})
    print('n',n,'E',E,'parity',parity,'W',W,'B4',lower,upper,'status',res.message)
    if res.x is None: return
    x=list(map(int,np.rint(res.x))); print(x[:m],x[m:])
    assert all(sum(p*q for p,q in zip(row,x))==v for row,v in zip(rows,vals))
    # exact MacWilliams check all even values
    B=[]
    for j in range(0,n+1,2):
        z=comb(n,j)+sum(c*kraw(n,j,(n-w)//2) for c,w in zip(x,W))
        assert z%1024==0,(j,z)
        B.append(z//1024)
    print('all MacWilliams nonnegative:',min(B)>=0)
for n in range(46,51):
    for parity in ([0,1] if n%2==0 else [None]):
        solve(n,parity)
