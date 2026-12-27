"""Small exact feasibility formulation for H dim2 projected f even profiles."""
from itertools import product
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm
import json,pathlib
import numpy as np
from collections import Counter
import argparse
W=np.array([[(-1)**((x&y).bit_count()%2) for x in range(128)]for y in range(128)],dtype=np.int64)
cert={}
for n,m,pat in [(18,4,0),(30,4,0),(18,0,1),(30,0,1)]:
    # f0 at the even r-weight point, odd r-support an affine circuit
    odd=[64]+[64^1<<i for i in range(6)]+[127]
    r=np.zeros(128,dtype=np.int64)
    if pat==0:r[0]=6;r[odd]=1
    else:r[0]=2;r[odd]=1;r[odd[0]]=5
    f=2*r; F=W@f
    # translate self-orthogonal factor to make all nontrivial weights divisible4
    def sign(x):return x if x%8==n%8 else -x
    b=np.zeros(128,dtype=np.int64);t=b.copy();b[0]=n;t[0]=48-n
    db=[];dt=[];ds=[]
    for i in range(1,128):
        if abs(F[i])==4:
            b[i]=sign(2);t[i]=F[i]//b[i]
        else:
            b[i]=sign(2);t[i]=F[i]//b[i]
            alt=sign(abs(F[i])//2);altt=F[i]//alt
            db.append((i,alt-b[i]));dt.append((i,altt-t[i]));ds.append(alt*alt-b[i]*b[i])
    k=len(db)
    A=np.zeros((257,k+256),dtype=np.int64)
    A[:128,:k]=np.array([W[:,i]*d for i,d in db]).T
    A[128:256,:k]=np.array([W[:,i]*d for i,d in dt]).T
    A[:128,k:k+128]=-128*np.eye(128,dtype=np.int64)
    A[128:256,k+128:]=-128*np.eye(128,dtype=np.int64)
    A[256,:k]=ds
    rhs=np.r_[-W@b,-W@t,0]
    for mb in range(m+1):
        rhs[-1]=128*(n+2*mb)-np.dot(b,b)
        upper=np.r_[np.ones(k),np.full(256,1 if m==0 else 4)]
        M=np.vstack([-A[:256,:k],A[:256,:k],A[256:,:k],-A[256:,:k],np.eye(k,dtype=np.int64),-np.eye(k,dtype=np.int64)])
        R=np.r_[-rhs[:256],rhs[:256]+128*upper[k:],rhs[-1],-rhs[-1],np.ones(k,dtype=np.int64),np.zeros(k,dtype=np.int64)].astype(np.int64)
        res=linprog(R,A_eq=M.T,b_eq=np.zeros(k),bounds=(0,1),method="highs")
        if res.fun>=-1e-6:print("NO CERT",n,pat,mb,res.message,res.fun);continue
        q=[Fraction(float(v)).limit_denominator(100000)for v in res.x];D=lcm(*(v.denominator for v in q));z=[int(v*D)for v in q]
        assert min(z)>=0
        assert all(sum(int(M[i,j])*z[i]for i in range(len(z)))==0 for j in range(k))
        rr=sum(int(R[i])*z[i]for i in range(len(z)))
        assert rr<0
        cert[f"{n}-{pat}-{mb}"]={"z":{i:v for i,v in enumerate(z)if v},"rhs":rr}
        print(n,m,pat,mb,"EXACT FARKAS",rr,"nonzero",sum(v!=0 for v in z),flush=True)
pathlib.Path("radius2/18_30_projected_even_cert.json").write_text(json.dumps(cert))
