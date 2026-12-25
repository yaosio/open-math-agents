"""Exact count of canonical labeled graphs with conditional weak-component
complement incidence forest, via Prüfer degree weights and edge partitions."""
from math import comb,factorial
from fractions import Fraction
from itertools import product
def connected_counts(n):
 A=[1]+[(2**(d-1)+1)**d for d in range(1,n+1)]
 C=[0]*(n+1)
 for d in range(1,n+1):
  C[d]=A[d]-sum(comb(d-1,k-1)*C[k]*A[d-k]for k in range(1,d))
 return C
def count(n):
 C=connected_counts(n)
 T=[0]*(n+1);F=[1]
 for m in range(1,n+1):
  v=m+1;N=v-2
  p=[Fraction(C[d],factorial(d-1))for d in range(1,m+1)]
  a=[Fraction(0)]*(N+1);a[0]=1
  for _ in range(v):
   a=[sum((a[j-k]*p[k]for k in range(min(j,len(p)-1)+1)),Fraction(0))for j in range(N+1)]
  q=a[N]*factorial(N)*factorial(m)*2**m/factorial(v)
  assert q.denominator==1;T[m]=q.numerator
  F.append(sum(comb(m-1,k-1)*T[k]*F[m-k]for k in range(1,m+1)))
 return F[-1],C,T
def brute(n):
 rows=[]
 for e in range(2*n):rows.append([sum(x)for x in product(*[[0,1<<(2*j),1<<(2*j+1)]for j in range(n)if j!=e//2])]+[1<<(e^1)])
 B=0
 for a in product(*rows):
  d=list(range(2*n))
  def root(x):
   while d[x]!=x:x=d[x]
   return x
  for e,q in enumerate(a):
   if q==1<<(e^1):continue
   for p in range(2*n):
    if q>>p&1:d[root(e)]=root(p)
  c=[root(i)for i in range(2*n)];d=list(range(2*n));valid=True
  for i in range(n):
   x,y=root(c[2*i]),root(c[2*i+1])
   if x==y:valid=False;break
   d[x]=y
  B+=valid
 return B
for n in range(1,8):
 f,c,t=count(n);print(n,'complement forest graphs',f,'C',c,'tree',t,flush=True)
 if n<=3:
  b=brute(n);assert f==b;print('explicit match',b,flush=True)
