from math import comb,factorial
from time import perf_counter

def coeff(k,n,p,mod):
    N=k*n;d=p*(k-1)*n//2
    es=[(i,j) for i in range(N) for j in range(i+1,N) if i//n!=j//n]
    dic={(0,)*N:1}
    rem=[(k-1)*n*p]*N
    for i,j in es:
        rem[i]-=p;rem[j]-=p
        nxt={}
        for s,v in dic.items():
            for b in range(p+1):
                a=p-b
                if not (d-rem[i]<=s[i]+a<=d and d-rem[j]<=s[j]+b<=d):continue
                t=list(s);t[i]+=a;t[j]+=b;t=tuple(t)
                nxt[t]=(nxt.get(t,0)+v*((-1)**b)*comb(p,b))%mod
        dic={s:v for s,v in nxt.items() if v}
    return dic.get((d,)*N,0)

def vp(m,p):
    a=0
    while m%p==0:m//=p;a+=1
    return a

# published/prior independent exact C values or independent regular-histogram DP residues.
controls=[(2,2,2,90),(2,2,3,297200),(3,2,2,99630),(3,2,3,143934466326000),
          (4,2,2,589557528),(2,4,2,10)] # last left C known modulo16
for k,m,p,raw_left in controls:
    M=p**(vp(m,p)+1);q=factorial(k);t=perf_counter()
    right=coeff(k,m,p,q*M)
    assert right%q==0 and raw_left%q==0
    l=(raw_left//q)%M;r=right//q
    assert l==r
    print(k,m,p,'normalized residue',r,'mod',M,'seconds',perf_counter()-t,flush=True)
