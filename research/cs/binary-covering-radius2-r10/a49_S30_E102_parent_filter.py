import json,collections
from functools import lru_cache
H=[h for h in json.load(open('a49-general-plane-pack-v3-rem.json'))['30']if sum((i+1)**2*c for i,c in enumerate(h))==102]
def fit(h,c):
 extra=[i+1 for i,v in enumerate(h)for _ in range(v)if i];extra.remove(5);extra.sort(reverse=True)
 @lru_cache(None)
 def rec(j,a,b,k):
  if j==len(extra):return a+k>=15
  x=extra[j]
  if a>=x and rec(j+1,a-x,b,k+1):return True
  for i,v in enumerate(b):
   if v>=x and (not i or b[i-1]!=v):
    q=list(b);q[i]-=x
    if rec(j+1,a,tuple(sorted(q)),k):return True
  return False
 return rec(0,c[0]-5,tuple(sorted(c[1:])),0)
P=set()
for l in open('a49-X6-all-E102-profiles.log'):
 if not l.startswith('Q'):continue
 p=l.split();b,t,e,g=map(int,p[1:5]);co=int(p[6])
 if e>23:continue
 B=tuple(map(int,p[8].strip(',').split(',')));T=tuple(map(int,p[10].strip(',').split(',')))
 c=tuple(sum(B[j]*T[i^j]for j in range(16))-32 for i in range(16))
 if any(fit(h,c)for h in H):P.add((B,T,g,e,co))
print('profiles after histogram matching',len(P),flush=True)
G=[]
for a in range(1,16):
 for b in set(range(16))-{0,a}:
  S={0,a,b,a^b}
  for c in set(range(16))-S:
   U=S|{v^c for v in S}
   for d in set(range(16))-U:G.append(tuple((a if i&1 else 0)^(b if i&2 else 0)^(c if i&4 else 0)^(d if i&8 else 0)for i in range(16)))
D=[]
while P:
 b,t,g,e,co=next(iter(P));orb={(tuple(b[i]for i in p),tuple(t[i]for i in p),p.index(g),e,co)for p in G};hit=P&orb;P-=hit
 x,y,g1,ee,cc=min(orb);D.append((x,y,g1,ee,cc,len(hit)))
print('canonical',len(D),'types',collections.Counter((b[0],t[0],e,co,bool(g))for b,t,g,e,co,n in D),flush=True)
json.dump(D,open('a49-S30-E102-parent-canonical.json','w'))
with open('a49-S30-E102-parent-canonical.in','w')as f:
 for i,(B,T,g,e,c,n)in enumerate(D):print(i,g,c,e,*B,*T,file=f)
