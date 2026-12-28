# Diagnostic: trace short forward orbit and explore exact predecessor trees,
# looking for additional low-coordinate anchors, not a nonhalting proof.
from collections import deque,Counter
def f(x):
 u,v=x
 if u<v:return 4*u-1,v-u
 if u>v+1:return u-v,4*v+1
def back(x):
 u,v=x
 if u%4==3 and v>0:yield ((u+1)//4,v+(u+1)//4)
 if v%4==1 and v>=5 and u>=2:yield (u+(v-1)//4,(v-1)//4)
s=(3,1);seen={s};Q=deque([s]);best={}
for n in range(1000):
 while Q:
  x=Q.popleft()
  for y in back(x):
   assert f(y)==x
   if y not in seen:seen.add(y);Q.append(y)
  mn=min(x)
  if mn<=100:best.setdefault(mn,[]).append((n,x))
 s=f(s)
 if s is None:print('HALT',n);break
 if s not in seen:seen.add(s);Q.append(s)
print(len(seen),'reachable nodes after 1000 forward spine steps')
for k in sorted(best)[:15]:
 print('min',k,'count',len(best[k]),'examples',[(n,x) for n,x in best[k][:15]])
