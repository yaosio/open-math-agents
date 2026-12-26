"""All-order quadratic enumeration of the no-free-head exceptions.
Uses the verified four/five-run witness theorem as the only case split.
"""
from itertools import product,combinations
import sys,time
from generate_rare_collisions import free,key
def normalized_nohead(N):
 out=set()
 def check(A,tail,I):
  t=(A,)+tuple(tail)
  assert len(t)==N and sum(t)==N
  if any(t[i]==I+3 and I in t[i+1:] for i in range(N)):return
  # Adjacent extreme order suffices to represent this word as an
  # integer F-rotation of a translated ternary string.
  v=tuple(a%5 for a in t)
  if any(free((b,)+v[1:])for b in range(5)):return
  out.add(key(v))
 for I in (-1,0):
  vals=range(I,I+4)
  for A in vals:
   M=N-1;target=N-A
   for r in (1,2,3):
    for s in product(vals,repeat=r):
     if any(a==b for a,b in zip(s,s[1:])):continue
     if r==1:
      if s[0]*M==target:check(A,(s[0],)*M,I)
      continue
     # Choose two distinct symbol runs as pivots; at most one free
     # run length remains. Exact sum and mean determine both pivots.
     i,j=next((i,j)for i,j in combinations(range(r),2)if s[i]!=s[j])
     freeidx=next((k for k in range(r)if k not in (i,j)),None)
     for v in (range(1,M)if freeidx is not None else [0]):
      total=M-v;sm=target-(v*s[freeidx] if freeidx is not None else 0)
      val=sm-total*s[j];den=s[i]-s[j]
      if val%den:continue
      x=val//den;y=total-x
      if min(x,y)<1:continue
      lens=[0]*r;lens[i]=x;lens[j]=y
      if freeidx is not None:lens[freeidx]=v
      check(A,tuple(z for z,n in zip(s,lens)for _ in range(n)),I)
   for a in range(I,I+3):
    b=a+1
    if 1 not in (a,b):
     if M>2:continue
     for t in product((a,b),repeat=M):
      if sum(t)==target:check(A,t,I)
    else:
     v=a if b==1 else b
     count=(target-M)//(v-1)
     if not 0<=count<=2 or count>M:continue
     for inds in combinations(range(M),count):
      inds=set(inds);check(A,tuple(v if i in inds else 1 for i in range(M)),I)
 return out
if __name__=='__main__':
 for N in map(int,sys.argv[1:]):
  t=time.monotonic();O=normalized_nohead(N)
  print(N,len(O),'sec',round(time.monotonic()-t,4),flush=True)
