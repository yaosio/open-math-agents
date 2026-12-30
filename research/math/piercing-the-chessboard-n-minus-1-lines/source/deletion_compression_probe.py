"""Test a general deterministic deletion/injection on arbitrary line strips.
A failed image certificate is a barrier to this compression, not to the conjecture.
"""
from itertools import product
from math import gcd
from integer_transversal import solve, verify

def family(n,kmax=5):
    G=list(product(range(n),repeat=2))
    C=set(product(range(1,n-1),repeat=2))
    out={}
    for a in range(0,kmax+1):
        for b in range(-kmax,kmax+1):
            if gcd(a,b)!=1:continue
            if not a and b<0:continue
            w=abs(a)+abs(b)
            if not w:continue
            vals=[a*x+b*y for x,y in G]
            for c4 in range(4*min(vals)-2*w+1,4*max(vals)+2*w,4):
                S=frozenset(p for p,v in zip(G,vals) if abs(4*v-c4)<2*w)
                if not (S&C):continue
                s0=(int(a<0),int(b<0));s1=(1-s0[0],1-s0[1])
                # Use either extreme vertex for zero coefficient, still gap w.
                mapping={}
                for p in product(range(n-1),repeat=2):
                    u=(p[0]+s0[0],p[1]+s0[1])
                    v=(p[0]+s1[0],p[1]+s1[1])
                    q=u if 4*(a*u[0]+b*u[1])<=c4-2*w else v
                    assert q not in S and q not in mapping
                    mapping[q]=p
                out.setdefault((S,tuple(sorted(mapping.items()))),(a,b,c4,S,mapping))
    return list(out.values())

def bad(L,M):
    P=[L[4][p] for p in M[3] if p in L[4]]
    ans=solve(P)
    if verify(P,ans):return None
    return ans

if __name__=='__main__':
    n=7
    F=family(n,4)
    print('strips',len(F),flush=True)
    for i,L in enumerate(F):
        for j in range(i):
            M=F[j]
            if L[3]==M[3]:continue
            # Same sign slopes and both actual traces central.
            if L[0]*L[1]*M[0]*M[1]<=0:continue
            B=bad(L,M)
            if B is None:continue
            C=bad(M,L)
            if C:
                print('mutual blocking',L[:3],M[:3],
                      'witnesses',B,C,'unions',len(L[3]|M[3]),flush=True)
                raise SystemExit
    print('none')
