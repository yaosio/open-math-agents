import json,sys,itertools
from functools import lru_cache
j=json.load(open(sys.argv[1]));cats=j['cats'];S={x:cats[k] for k,x,sg in j['slots']}
@lru_cache(None)
def pool(x):
 p,u,*_=S[x];out=[]
 for ss in itertools.product((1,2),repeat=u.bit_count()):
  q=[0]*4
  for i,a in zip([i for i in range(4) if u>>i&1],ss):q[i]=a
  out.append(tuple(p)+tuple(q))
 return out
def dist(a,b):return sum(x!=y for x,y in zip(a,b))
@lru_cache(None)
def pair(x,y):
 return [[dist(a,b)>=3 for b in pool(y)] for a in pool(x)]
def feasible(slots):
 # Independent literal distance constraints with forward filtering.
 slots=sorted(slots,key=lambda x:len(pool(x)))
 P=[list(range(len(pool(x)))) for x in slots]
 def rec(i,ps):
  if i==len(slots):return True
  for a in ps[0]:
   q=[];ok=True
   for j,b in enumerate(ps[1:],i+1):
    m=pair(slots[i],slots[j])[a];r=[z for z in b if m[z]]
    if not r:ok=False;break
    q.append(r)
   if ok and rec(i+1,q):return True
  return False
 return rec(0,P)
Q=json.load(open('/tmp/a373-linear4-cuts.json'))
for i,q in enumerate(Q):
 assert not feasible(q),q
 if i%4000==0:print('checked',i,flush=True)
print('All',len(Q),'four-slot cuts independently literal verified',flush=True)
