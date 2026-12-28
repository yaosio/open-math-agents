# Search for a finite modular nonhalting certificate based on dual hyperplanes.
# This differs from forward nondeterministic residue closure: safe states
# are exactly those with no pullback stop-line in the dual orbit modulo m.
from collections import deque
from math import gcd
for m in [2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,37,41,43,47,49,64,81,125,128]:
 Q=deque([(1%m,1%m,0),(1%m,1%m,1%m)]);S=set(Q)
 while Q:
  a,c,e=Q.popleft()
  for t in [(a,(a+4*c)%m,(e+c)%m),((4*a+c)%m,c,(e+a)%m)]:
   if t not in S:S.add(t);Q.append(t)
 U=set()
 for u in range(m):
  for v in range(m):
   if any((c*u-a*v-e)%m==0 for a,c,e in S):U.add((u,v))
 print(m,'dual states',len(S),'safe',m*m-len(U),flush=True)
 if len(U)<m*m:
  u,v=3,1
  for i in range(1000):
   if (u%m,v%m) not in U:print('PROOF CERTIFICATE',m,i,u,v);break
   if u<v:u,v=4*u-1,v-u
   elif u>v+1:u,v=u-v,4*v+1
   else:print('HALT',i,u,v);break
