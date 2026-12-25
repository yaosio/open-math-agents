"""Count canonical labeled unary-guard action graphs whose literal dependency
graph (including own-complement arcs for unconditional rows) is acyclic.
Inclusion-exclusion on nonempty source sets, quotienting by pair symmetry.
"""
from functools import lru_cache
from math import comb
from itertools import product
def count(n):
 @lru_cache(None)
 def F(a,b):
  c=n-a-b
  if not b and not c:return 1
  half=3**a*2**(b-1)+1 if b else 0
  whole=3**a*2**b+1
  total=0
  for x in range(b+1):
   for y in range(c+1):
    for z in range(c-y+1):
     k=x+2*y+z
     if not k:continue
     ways=comb(b,x)*comb(c,y)*comb(c-y,z)*2**z
     total+=(-1)**(k+1)*ways*half**x*whole**(2*y+z)*F(a+x+y,b-x+z)
  return total
 return F(0,0)
def brute(n):
 row=[]
 for e in range(2*n):
  row.append([sum(x)for x in product(*[[0,1<<(2*j),1<<(2*j+1)]for j in range(n)if j!=e//2])]+[1<<(e^1)])
 total=0
 for a in product(*row):
  have=0
  while True:
   new=have
   for i,p in enumerate(a):
    if p==1<<(i^1) or not p&~have:new|=1<<i
   if new==have:break
   have=new
  total+=have==(1<<(2*n))-1
 return total
if __name__=='__main__':
 for n in range(1,8):
  x=count(n)
  print(n,'acyclic',x,'all', (3**(n-1)+1)**(2*n),flush=True)
  if n<=3:
   y=brute(n);assert x==y;print('brute match',y,flush=True)
