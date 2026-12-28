from itertools import product,permutations
from time import perf_counter
P=list(permutations(range(3)))
def step(r,L):
 return L if r&(r-1) else (L&~r)
def cycle_colourable(L):
 n=len(L)
 if not n:return True
 for c in (1,2,4):
  if not L[0]&c:continue
  r=c
  for l in L[1:]:
   r=step(r,l) if r else 0
   if not r:break
  if r&~c:return True
 return False

def anchored(L):
 # The graph is an even cycle. With no forced singleton, two colors per list suffice.
 n=len(L);assert n%2==0 and all(L)
 try:i=next(i for i,l in enumerate(L) if not l&(l-1))
 except StopIteration:return True
 r=L[i]
 for j in range(1,n):
  r=step(r,L[(i+j)%n])
  if not r:return False
 return bool(r&~L[i])

def lists(a,pi):
 m=len(a)//2
 return [7^((1<<a[i])|(1<<pi[a[(i+m)%(2*m)]])) for i in range(2*m)]

if __name__=='__main__':
 for n in range(2,10,2):
  for L in product(range(1,8),repeat=n):
   assert cycle_colourable(L)==anchored(L)
  print('list checks',n,7**n,flush=True)
  if n>=6:break
 for m in range(1,10):
  count=0;first=None;t=perf_counter()
  for tail in product(range(3),repeat=2*m-1):
   a=(0,)+tail
   if not any(anchored(lists(a,pi)) for pi in P):
    count+=1
    if first is None:first=a
  print('aligned length',2*m,'bad',count,'first',first,'seconds',perf_counter()-t,flush=True)
  if count:break
