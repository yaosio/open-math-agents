from collections import deque,Counter
import json
def rot(x):return sum((0,2,3,1)[(x>>(2*i))&3]<<(2*i) for i in range(3))
def rep(x):return min(x,rot(x),rot(rot(x)))
P=sorted(set(rep(x) for x in range(1,64)));index={x:i for i,x in enumerate(P)}
def vec(x):return (x&3,x>>2&3,x>>4&3)
def num(v):return v[0]|v[1]<<2|v[2]<<4
gen=[lambda a,b,c:(b,a,c),lambda a,b,c:(b,c,a),lambda a,b,c:(a^b,b,c),lambda a,b,c:((0,2,3,1)[a],b,c)]
# Semilinear conjugation is also allowed.
gen+=[lambda a,b,c:tuple((0,1,3,2)[x] for x in (a,b,c))]
perms=[[index[rep(num(g(*vec(p))))] for p in P] for g in gen]
def encode(s):return sum(int(x)<<(2*i) for i,x in enumerate(s))
def decode(x):return tuple(x>>(2*i)&3 for i in range(21))
def move(x,p):
 return sum((x>>(2*i)&3)<<(2*j) for i,j in enumerate(p))
remaining={encode(l.strip()) for l in open("a50-order3-a8-profiles.txt")};classes=[]
print('unique normalized profiles',len(remaining),flush=True)
while remaining:
 x=min(remaining);seen={x};q=deque([x])
 while q:
  y=q.popleft()
  for p in perms:
   z=move(y,p)
   if z not in seen:seen.add(z);q.append(z)
 hit=remaining&seen;remaining-=hit
 cl=dict(rep=decode(x),orbit=len(seen),normalized=len(hit))
 print(cl,flush=True);classes.append(cl)
json.dump(dict(P=P,classes=classes),open('a50-order3-a8-profile-orbits.json','w'),indent=2)
