"""One-sided polynomial search for complementary nonsingular binary principal minors.

det(A+D B D) = sum_S det(A[V-S]) det(B[S]) prod_{i in S} d_i^2.
Fix a nonzero random evaluation, then force each vertex by deleting its
row/column from either summand. Use rank-two inverse updates in GF(256).
Failure to find a nonzero evaluation is inconclusive; returned witnesses
are verified exactly in F2. For n >= 256 choose a larger field instead.
"""
import numpy as np
from ribbon_twins import rank
from time import perf_counter

def tables():
    x=np.arange(256,dtype=np.uint16);u=x[:,None].copy();v=x[None,:].copy();M=np.zeros((256,256),dtype=np.uint16)
    for _ in range(8):
        M^=np.where(v&1,u,np.uint16(0));u=(u<<1)^np.where(u&128,np.uint16(0x11b),np.uint16(0));v>>=1
    M=M.astype(np.uint8);I=np.zeros(256,dtype=np.uint8)
    for i in range(1,256):I[i]=np.flatnonzero(M[i]==1)[0]
    return M,I
MUL,INV=tables()

def inverse(A):
    A=A.copy();n=len(A);I=np.eye(n,dtype=np.uint8)
    for i in range(n):
        nz=np.flatnonzero(A[i:,i])
        if not len(nz):return None
        j=i+int(nz[0])
        if i!=j:A[[i,j]]=A[[j,i]];I[[i,j]]=I[[j,i]]
        k=INV[A[i,i]];A[i]=MUL[k,A[i]];I[i]=MUL[k,I[i]]
        c=A[:,i].copy();c[i]=0
        A^=MUL[c[:,None],A[i]];I^=MUL[c[:,None],I[i]]
    return I

def remove_row_col(G,X,i):
    # G inverse of total; X symmetric summand to remove at i.
    # Update U V^t, U=[e_i,b], V=[b+b_i e_i,e_i].
    b=X[:,i].copy();v=b.copy();v[i]=0
    g=G[:,i].copy();h=np.bitwise_xor.reduce(MUL[G,b[None,:]],axis=1)
    # G symmetric. K=I+V^t G U, rank-two matrix.
    a=1^int(np.bitwise_xor.reduce(MUL[v,g]));c=int(np.bitwise_xor.reduce(MUL[v,h]))
    d=int(g[i]);e=1^int(h[i]);det=int(MUL[a,e]^MUL[c,d])
    if not det:return None
    k=INV[det];p=MUL[k,MUL[e,g]^MUL[d,h]];q=MUL[k,MUL[c,g]^MUL[a,h]]
    r=h^MUL[b[i],g]
    return G^MUL[p[:,None],r[None,:]]^MUL[q[:,None],g[None,:]]

def binary(rows):
    n=len(rows);return np.array([[(s>>i)&1 for i in range(n)] for s in rows],dtype=np.uint8)

def witness(Arows,Brows=None,forcedA=0,forcedB=0,attempts=4,rng=None):
    if Brows is None:Brows=Arows
    n=len(Arows);full=(1<<n)-1
    assert n<256 and len(Brows)==n and not forcedA&forcedB
    if not n:return 0
    if rng is None:rng=np.random.default_rng()
    A=binary(Arows);B=binary(Brows)
    assert np.array_equal(A,A.T) and np.array_equal(B,B.T)
    for i in range(n):
        if forcedA>>i&1:B[i,:]=B[:,i]=0
        if forcedB>>i&1:A[i,:]=A[:,i]=0
    for _ in range(attempts):
        d=rng.integers(0,256,n,dtype=np.uint8)
        X=A.copy();Y=MUL[d[:,None],MUL[B,d[None,:]]]
        G=inverse(X^Y)
        if G is None:continue
        S=forcedB
        for i in range(n):
            if (forcedA|forcedB)>>i&1:continue
            W=remove_row_col(G,Y,i)
            if W is not None:
                Y[i,:]=Y[:,i]=0
            else:
                W=remove_row_col(G,X,i);assert W is not None
                X[i,:]=X[:,i]=0;S|=1<<i
            G=W
        assert rank(Arows,full^S)==n-S.bit_count() and rank(Brows,S)==S.bit_count()
        assert S&forcedA==0 and S&forcedB==forcedB
        return S
    return None

def exact(A,B,a=0,b=0):
    n=len(A);full=(1<<n)-1;z=full&~(a|b);s=z
    while True:
        S=s|b
        if rank(A,full^S)==n-S.bit_count() and rank(B,S)==S.bit_count():return S
        if not s:return None
        s=(s-1)&z

if __name__=='__main__':
    import random
    rng=random.Random(5713);ng=np.random.default_rng(21591);st=perf_counter();yes=no=0
    def mat(n):
        rows=[0]*n
        for i in range(n):
            for j in range(i+1):
                if rng.randrange(2):rows[i]|=1<<j;rows[j]|=1<<i
        return rows
    for n in range(1,11):
        for j in range(100):
            A=mat(n);B=mat(n) if j%2 else A;fa=fb=0
            for i in range(n):
                t=rng.randrange(6)
                if t==0:fa|=1<<i
                if t==1:fb|=1<<i
            w=exact(A,B,fa,fb);v=witness(A,B,fa,fb,attempts=6,rng=ng)
            assert (w is None)==(v is None),(A,B,fa,fb,w,v)
            if w is None:no+=1
            else:yes+=1
    print('Exact replay',yes,no,'seconds',perf_counter()-st)
