import json,itertools,time,sys
from collections import Counter,defaultdict
j=json.load(open('/tmp/a373-prefix2-slots.json'));cats=j['cats'];slots=j['slots'];D=defaultdict(list)
for k,x,sg in slots:D[k].append(x)
lookup={(tuple(p),u):i for i,(p,u) in enumerate(cats)}
def unpack(z,k):
 s=[0]*5;p=[[0]*k for _ in range(2)]
 for i in range(4,-1,-1):s[i]=z&63;z>>=6
 for i in range(1,-1,-1):
  a=z&255;z>>=8
  for j in range(k-1,-1,-1):p[i][j]=a%3;a//=3
 return p,s
def possible(p,s,ids):
 pools=[]
 for i in ids:
  m=[j for j in range(5) if s[j]>>i&1];pool=[]
  for w in itertools.product((1,2),repeat=len(m)):
   q=[0]*5
   for j,v in zip(m,w):q[j]=v
   pool.append(tuple(v[i] for v in p)+tuple(q))
  pools.append(pool)
 pools.sort(key=len)
 def rec(W):
  if not W:return True
  for x in W[0]:
   Q=[[y for y in q if sum(a!=b for a,b in zip(x,y))>=3] for q in W[1:]]
   if all(Q) and rec(Q):return True
   if not Q:return True
  return False
 return rec(pools)
known=set()
for k in [3,4,5]:
 t=time.monotonic();new=set();nrep=0
 for line in open(f'/tmp/a373-prefix2-atlas-{k}.txt'):
  nrep+=1;p,s=unpack(int(line),k)
  assert not possible(p,s,range(k));assert all(possible(p,s,[j for j in range(k) if j!=i]) for i in range(k))
  opts=[]
  for col in p:
   opts.append([tuple(a[x] for x in col) for a in itertools.permutations(range(3),max(col)+1)])
  P=set()
  for q in itertools.product(*opts):
   for r in itertools.permutations(range(2)):P.add(tuple(tuple(q[i][j] for i in r) for j in range(k)))
  U=set()
  for q in itertools.permutations(range(5)):U.add(tuple(sum(1<<i for i,c in enumerate(q) if s[c]>>j&1) for j in range(k)))
  for q in P:
   for u in U:
    ci=[lookup.get((a,b),-1) for a,b in zip(q,u)]
    if -1 in ci:continue
    freq=Counter(ci)
    if any(v>len(D[x]) for x,v in freq.items()):continue
    new.add(tuple(sorted(D[x][v-1] for x,v in freq.items())))
 new={q for q in new if not any(t in known for n in range(1,len(q)) for t in itertools.combinations(q,n))};known|=new
 print(k,'types independently literal verified',nrep,'clauses',len(new),'seconds',round(time.monotonic()-t,3),flush=True)
json.dump(sorted(known),open('/tmp/a373-prefix2-atlas-clauses.json','w'))
print('total',len(known),flush=True)
