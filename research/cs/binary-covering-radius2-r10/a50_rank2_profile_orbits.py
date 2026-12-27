from collections import deque
import json
profiles=set()
for l in open('a50-rank2-v3-profiles.txt'):
 w=l.split();a=w.index('A');b=w.index('B');f=w.index('F');profiles.add(tuple(map(int,w[a+1:b]+w[b+1:f]+w[f+1:])))
def perm(v,p):
 out=[0]*8
 for i in range(8):out[p[i]]=v[i]
 return tuple(out)
def lin(v,p):return perm(v[:8],p)+perm(v[8:16],p)+perm(v[16:],p)
def move(v):
 a,b,f=v[:8],v[8:16],v[16:]
 yield b+a+f
 for j in (1,2,4):
  p=[i^j for i in range(8)]
  yield perm(a,p)+b+perm(f,p)
  yield a+perm(b,p)+perm(f,p)
 yield lin(v,[((i&1)<<1)|((i&2)>>1)|(i&4) for i in range(8)])
 yield lin(v,[((i&2)<<1)|((i&4)>>1)|(i&1) for i in range(8)])
 yield lin(v,[i^((i>>1)&1) for i in range(8)])
remaining=set(profiles);reps=[]
while remaining:
 x=min(remaining);seen={x};q=deque([x])
 while q:
  y=q.popleft()
  for z in move(y):
   if z not in seen:seen.add(z);q.append(z)
 assert seen<=profiles
 remaining-=seen;reps.append(x);print(len(seen),x,flush=True)
print('classes',len(reps))
json.dump(reps,open('a50-rank2-v3-orbits.json','w'))
