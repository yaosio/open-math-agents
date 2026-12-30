from itertools import product
from collections import Counter
T={}
W={}
for a,b in product(range(-32,33),repeat=2):
 if (a+b)%3!=1:continue
 n=a*a-a*b+b*b;assert n%3==1
 f=(n-1)//3;q=2*(f%3)%3;k=(a%4,b%4,q)
 if k not in T or f<T[k]:T[k]=f;W[k]=(a,b)
assert len(T)==48
# Tail exclusion: n>= (a^2+b^2)/2 and all witnessed n < 33²/2.
assert 2*max(3*f+1 for f in T.values())<33**2
M={0:[9,5,1],1:[0,8,4],3:[6,2,10]}
d=Counter()
for a,b,q in sorted(T):
 n=(a*a-a*b+b*b)%4;x=T[a,b,q];y=M[n][q]
 assert x>=y and (x-y)%12==0
 d[x-y]+=1
 print('charge',a,b,q,x,y,x-y,*W[a,b,q])
print('extra charge distribution',d)
