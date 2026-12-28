"""Exact lcm identity checks and scalable logarithmic lattice diagnostic."""
from math import comb,lcm,log,lgamma
from time import perf_counter
def primes(n):
 s=bytearray(b'\x01')*(n+1);s[:2]=b'\0\0'
 for p in range(2,int(n**.5)+1):
  if s[p]:s[p*p::p]=b'\0'*((n-p*p)//p+1)
 return [p for p in range(2,n+1) if s[p]]
def check(nmax=80):
 L=[1]
 for i in range(1,2*nmax+1):L.append(lcm(i,L[-1]))
 for n in range(1,nmax+1):
  for h in range(1,n+1):
   C=1
   for i in range(0,n+1):C=lcm(C,comb(i+h,h))
   assert h*C==L[n+h],(n,h)
   M=C//comb(n+h,h)
   assert C%comb(n+h,h)==0 and L[n]%M==0
 print('exact identities',nmax*(nmax+1)//2)
def log_lcm(n,ps):
 return sum(log(p)*len(iter_powers(p,n)) for p in ps if p<=n)
def iter_powers(p,n):
 a=[];x=p
 while x<=n:a.append(x);x*=p
 return a
def estimate():
 for n in (1000,10000,100000):
  ps=primes(2*n);l=log_lcm(n,ps)
  for h in (n//10,n//4,n//2,n):
   m=log_lcm(n+h,ps)-log(h)-(lgamma(n+h+1)-lgamma(n+1)-lgamma(h+1))
   print('n,h',n,h,'old log-L',round(l,3),'new log-M',round(m,3),'log reduction',round(100*(1-m/l),2),'%')
if __name__=='__main__':
 t=perf_counter();check();estimate();print('seconds',perf_counter()-t)
