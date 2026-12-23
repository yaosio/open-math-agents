from math import gcd,prod
from sympy import n_order,isprime,divisor_count,factorint
def G(p,l):return (p**l-1)//(p-1)
def v(p,n):
    k=0
    while n%p==0:n//=p;k+=1
    return k
p,q,T,B=3,11,2,210
stocks=[37,13421,1623931,31,71]
orders=[6,10,14,30,70]
assert [int(n_order(q,r)) for r in stocks]==orders
assert all(isprime(r) and B%d==0 and r not in [2,p,q] for r,d in zip(stocks,orders))
R=prod(stocks);sigR=prod(r+1 for r in stocks)
assert G(q,B)%R==0 and v(2,sigR)>=T*p-1 and sigR%q
b=B-v(q,G(2,T))-1
counts=[0,0]
for a in range(1,101):
    for i,S in enumerate((T,T*p)):
        k=v(q,G(2,S));x=a+v(p,G(q,b+k+1))+v(p,sigR)+v(p,G(2,S));y=b+k
        if G(p,x+1)%q==0:continue
        m=p**x*q**y*2**(S-1)*R
        sigma=G(p,x+1)*G(q,y+1)*G(2,S)*sigR
        assert m//gcd(m,sigma)==p**a*q**b
        counts[i]+=1;break
    else:raise AssertionError
assert sum(counts)==100
print('composite orders',orders,'exact witnesses by row',counts)
p,q,T,B=13,19,12,223092870
assert v(q,G(2,T))==v(q,G(2,T*p))==0
assert v(p,G(2,T*p))==v(p,G(2,T))+1
odd=B//2
assert odd%2 and divisor_count(odd)==256 and sum(factorint(odd).values())==8
print('large example divisor count',divisor_count(odd),'old layer count',sum(factorint(odd).values()))
