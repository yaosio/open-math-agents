from functools import lru_cache
def parts(s,c,start=3,p=()):
 if not c:yield p;return
 for m in range(start,min(s//2,11,c+2)+1):yield from parts(s,c-m+2,m,p+(m,))
def feasible(s,u,ms):
 if (2*u-sum(2*m*(m-2) for m in ms)-s*(s-1))%3:return False
 p=[(tuple((mask>>i)&1 for i in range(len(ms))),(s-1+sum((m-2) for i,m in enumerate(ms) if mask>>i&1))%3) for mask in range(1<<len(ms))]
 # Each vertex not incident to a high direction needs (s-1)%3 unique incident edges.
 if max(0,s-sum(2*m for m in ms))*((s-1)%3)>2*u:return False
 @lru_cache(None)
 def rec(n,r,u2):
  if u2<0 or any(x<0 or x>n for x in r):return False
  if max(0,n-sum(r))*((s-1)%3)>u2:return False
  if not n:return u2%3==0
  for v,c in p:
   if all(0<=a-b<n for a,b in zip(r,v)) and rec(n-1,tuple(a-b for a,b in zip(r,v)),u2-c):return True
  return False
 return rec(s,tuple(2*m for m in ms),2*u)
for s in [14,16,18,20]:
 for c in range(12):
  out=[]
  for u in range(c+1):
   for ms in parts(s,c-u):
    if feasible(s,u,ms):out.append((u,ms))
  if out:print(s,c,out,flush=True);break
