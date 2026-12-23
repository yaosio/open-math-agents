from math import gcd,lcm
from sympy import primerange,n_order
from itertools import islice
def G(p,l):return (p**l-1)//(p-1)
def v(p,n):
    e=0
    while n%p==0:n//=p;e+=1
    return e
def den(f):
    m=s=1
    for r,e in f.items():m*=r**e;s*=G(r,e+1)
    return m//gcd(m,s)
results=[]
for p,q in [(3,5),(3,7),(5,7),(5,11),(7,11),(13,17)]:
    T=lcm(int(n_order(2,p)),int(n_order(2,q)));K=T-1
    j,k=v(p,G(2,T)),v(q,G(2,T))
    gate=int(n_order(p,q))
    pools=[(r,int(n_order(p,r)) if p%r!=1 else r,v(p,r+1)) for r in primerange(3,30000) if r not in (p,q) and (r+1)%q and v(p,r+1)<=1]
    slots={0:None,1:None}
    for L in range(2,7000):
        if L%gate==0:continue
        u=[r for r,o,c in pools if L%o==0 and c==1];z=[r for r,o,c in pools if L%o==0 and c==0]
        if len(u)>=K and slots[0] is None:slots[0]=(L,u[:K],0)
        elif len(u)<K and slots[1] is None:
            i=K-len(u);E=T*p**i-1
            if len(u)+len(z)>=E:slots[1]=(L,u+z[:max(0,E-len(u))],i)
        if all(slots.values()):break
    for key,s in slots.items():
        if s is None:continue
        L,R,i=s; E=T*p**i-1; assert sum(v(2,r+1) for r in R)>=E
        assert j+i+sum(v(p,r+1) for r in R)==j+K
        assert v(q,G(2,E+1))==k and v(p,G(2,E+1))==j+i
        for b in range(1,11):
            x=L-1;y=b+k;a=x-v(p,G(q,y+1))-j-K
            if a<1:continue
            assert den({p:x,q:y,2:E,**{r:1 for r in R}})==p**a*q**b
            results.append((p,q,key,i,L,a,b,len(R)))
        print('pair',p,q,'branch',key,'binary lift',i,'length',L,'root count',len(R))
    if any(r[2]==0 for r in results) and any(r[2]==1 for r in results):break
print('independent exact gcd witnesses',len(results))
assert results
