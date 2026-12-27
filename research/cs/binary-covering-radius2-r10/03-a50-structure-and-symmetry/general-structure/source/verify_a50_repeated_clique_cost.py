from functools import lru_cache
def patterns(s,c,start=3,p=()):
 if c==0:yield p;return
 for m in range(start,min(s//2,11,c+2)+1):
  yield from patterns(s,c-m+2,m,p+(m,))
def feasible(s,ms):
 q=-(s-1)%3
 if sum(2*m*(m-2) for m in ms)<s*q:return False
 if (sum(2*m*(m-2) for m in ms)-s*q)%3:return False
 masks=[tuple((u>>i)&1 for i in range(len(ms))) for u in range(1<<len(ms)) if sum((ms[i]-2) for i in range(len(ms)) if u>>i&1)%3==q]
 @lru_cache(None)
 def rec(n,rem):
  if not n:return not any(rem)
  if any(x<0 or x>n for x in rem):return False
  for v in masks:
   if all(0<=r-w<n for r,w in zip(rem,v)) and rec(n-1,tuple(r-w for r,w in zip(rem,v))):return True
  return False
 return rec(s,tuple(2*m for m in ms))
for s in range(13,21):
 if s!=17:
  for i in range(13):
   p=[m for m in patterns(s,i) if feasible(s,m)]
   if p:print(s,'minimum relaxed cost',i,p,flush=True);break
 else:
  for i in range(7):
   p=[m for m in patterns(s,i) if feasible(s,m)]
   print(s,'cost',i,p,flush=True)
   assert p==({5:[(3,3,3,4)],6:[(3,3,3,3,4)]}.get(i,[]))
