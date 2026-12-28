from functools import lru_cache
from collections import Counter
def ss(w):
 if len(w)%2 or any(c%2 for c in Counter(w).values()):return False
 @lru_cache(None)
 def f(i,q):
  if i==len(w):return not q
  if len(q)>len(w)-i:return False
  c=w[i]
  if q and q[0]==c and f(i+1,q[1:]):return True
  return f(i+1,q+c)
 return f(0,'')
def greedy(w):
 q=''
 for c in w:
  if q and q[0]==c:q=q[1:]
  else:q+=c
 return not q
F=['']
for n in range(1,17):
 N=[];bad=0;miss=0;first=None
 for w in F:
  for c in '0123'[:min(4,1+len(set(w)))]:
   v=w+c
   # canonical alphabet labels 0,1,... in first appearance order
   if not any(ss(v[i:]) for i in range(n%2,n,2)):
    N.append(v)
   elif not any(ss(v[i:]) for i in range(2+(n%2),n,2)) and ss(v):
    bad+=1
    if not greedy(v):
     miss+=1
     if first is None:first=v
 print(n,len(N),bad,miss,first,flush=True)
 F=N
