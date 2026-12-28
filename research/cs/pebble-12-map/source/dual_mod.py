# Dual pullback coefficients c*u - a*v - e for stop line.
from collections import deque
for m in list(range(2,21))+[23,25,27,29,31,32,37,41,43,47,59,64]:
 for e0 in [0,1]:
  s=(1%m,1%m,e0%m);Q=deque([s]);seen={s};hit=False
  while Q:
   a,c,e=Q.popleft()
   if (3*c-a-e)%m==0:hit=True;break
   for t in [(a,(a+4*c)%m,(e+c)%m),((4*a+c)%m,c,(e+a)%m)]:
    if t not in seen:seen.add(t);Q.append(t)
  if not hit:print("EXCLUDED",m,e0,len(seen))
 print("m",m,"hit both")
