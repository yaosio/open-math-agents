"""Exact complete suffix-orbit moment diagnostics, not proof of full exponent density.
The ordinary general CLT is in notes/suffix-clt.md. All counts/sums integer.
"""
import numpy as np,sys
g=np.array([0,4,-1,3,-2,2,-3,1,-4,0],dtype=np.int8)
def cycle(m):
    Y=np.arange(1,1<<m,4,dtype=np.int64)
    S=np.zeros(len(Y),dtype=np.int16)
    for i in range(m):
        d=10*Y//(1<<(m-i))
        S+=g[d]
        Y=(5*Y)&((1<<(m-i-1))-1)
    T=S.astype(np.int64);assert np.all(Y==0)
    return len(S),int(np.count_nonzero(S<0)),int(np.count_nonzero(S==0)),int(T.sum()),int((T*T).sum()),int((T**4).sum())
if __name__=='__main__':
    for m in map(int,sys.argv[1:] or [4,8,12,16,20,24]):
        N,neg,zero,s1,s2,s4=cycle(m)
        print(m,N,neg,zero,s1,s2,s4,'negative fraction',neg/N,'E(Z)/sqrt(m)',s1/N/(m**.5),'E(Z^2)/m',s2/N/m,'E(Z^4)/m^2',s4/N/m**2,flush=True)
