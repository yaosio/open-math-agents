from itertools import product
from collections import Counter
T={};W={};L={}
for a,b in product(range(-64,65),repeat=2):
 if (a+b)%3!=1:continue
 n=a*a-a*b+b*b;assert n%3==1
 f=(n-1)//3;q=2*(f%3)%3;k=(a%4,b%4,b%3,q)
 if k not in T or f<T[k]:T[k]=f;W[k]=(a,b)
assert len(T)==144
assert 2*max(3*f+1 for f in T.values())<65**2
for a,b,t,q in T:L[a,b,q]=min(T[a,b,k,q] for k in range(3))
D=Counter();M={0:[9,5,1],1:[0,8,4],3:[6,2,10]}
for a,b,t,q in sorted(T):
 x=T[a,b,t,q];y=L[a,b,q];z=M[(a*a-a*b+b*b)%4][q]
 assert x>=y>=z and (x-z)%12==0
 D[x-y]+=1
 print('charge',a,b,t,q,x,y,z,x-y,*W[a,b,t,q])
print('extra over sum residue only',D,'max',max(T.values()))
