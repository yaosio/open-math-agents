"""Exact symbolic probe for rational hypergeometric telescopers at negative offsets.
This is a counterexample-construction diagnostic, not enumeration of the original problem.
"""
import sympy as s
from sympy.concrete.gosper import gosper_term
from time import perf_counter
k=s.symbols('k',integer=True)
def probe(a,c,b,d):
 N=a*k+b;h=c*k+d
 # use rising factorials, simplify rational block sum
 V=s.prod(N+h+j for j in range(a));U=s.prod(N+1+j for j in range(a))
 P=s.cancel((V-U)/(h-1))
 u=s.factorial(N)*P/s.factorial(N+h+a-1)
 return gosper_term(u,k)
t=perf_counter();count=0
for a in range(1,5):
 for c in range(1,5):
  for b in range(1,a+1):
   for d in range(-1,-11,-1):
    count+=1
    g=probe(a,c,b,d)
    if g is not None:
     print('TELESCOPE',a,c,b,d,g,flush=True)
     raise SystemExit
   print('progress',a,c,b,count,perf_counter()-t,flush=True)
print('none',count,perf_counter()-t)
