import itertools,collections,json,sys,time
p='cwcode27/agent-involution-anneal.log'
s=open(p).read().strip().splitlines()
i=max(i for i,x in enumerate(s) if x.startswith('best '))
rows=[tuple(map(int,x.split())) for x in s[i+1:i+14]]
pairs={(a,b,t):j for j,(a,b,t) in enumerate((a,b,t) for a in range(13) for b in range(a+1,13) if not (a<12 and a//2==b//2) for t in range(2))}
def masks(row):
 gs=[x//2 for x in row];gm=sum(1<<g for g in gs); pm=0
 for x,y in itertools.combinations(sorted(row),2):
  a,b=x//2,y//2
  if (a,b,(x^y)&1) not in pairs:return None
  pm|=1<<pairs[a,b,(x^y)&1]
 return gm,pm
m=[masks(r) for r in rows];print('seed',s[i],rows,flush=True)
assert all(x is not None for x in m)
bad=[(i,j) for i,j in itertools.combinations(range(13),2) if m[i][1]&m[j][1]];print('bad',bad,flush=True)
C=[]
for gs in itertools.combinations(range(13),5):
 if any(a<12 and a//2==b//2 for a,b in itertools.combinations(gs,2)):continue
 for ss in itertools.product(range(2),repeat=4):
  r=tuple(2*g+t for g,t in zip(gs,(0,)+ss));gm,pm=masks(r);C.append((gm,pm,r))
print('candidates',len(C),flush=True)
nodes=0
def dfs(defs,active,got):
 global nodes;nodes+=1
 if not any(defs):return got
 # choose group with smallest candidate count relative need
 req=[i for i,d in enumerate(defs) if d]
 by={g:[] for g in req}
 for c in active:
  for g in req:
   if c[0]>>g&1:by[g].append(c)
 if any(len(by[g])<defs[g] for g in req):return
 g=min(req,key=lambda g:len(by[g])/defs[g])
 for c in by[g]:
  d=[p-(c[0]>>j&1) for j,p in enumerate(defs)]
  if min(d)<0:continue
  gm=sum(1<<j for j,p in enumerate(d) if p)
  a=[x for x in active if not(x[1]&c[1]) and x[0]&~gm==0]
  rv=dfs(d,a,got+[c[2]])
  if rv is not None:return rv
for sz in range(1,8):
 t=time.time();tested=0
 for rem in itertools.combinations(range(13),sz):
  if any(i not in rem and j not in rem for i,j in bad):continue
  fixed=[rows[j] for j in range(13) if j not in rem]; pm=0;defs=[5]*13
  for j in range(13):
   if j in rem:continue
   pm|=m[j][1]
   for x in rows[j]:defs[x//2]-=1
  gm=sum(1<<j for j,p in enumerate(defs) if p)
  active=[x for x in C if x[0]&~gm==0 and not x[1]&pm]
  tested+=1
  rv=dfs(defs,active,[])
  if rv is not None:
   out=fixed+rv; B=[sorted(r) for r in out]+[sorted(x^1 for x in r) for r in out]+[[26,4*i,4*i+1,4*i+2,4*i+3] for i in range(6)]
   assert len(B)==32 and all(len(set(a)&set(b))<=1 for a,b in itertools.combinations(B,2))
   json.dump(B,open('cwcode27/agent-involution-solution.json','w')); print('FOUND',rem,rv,flush=True);sys.exit()
 print('sz',sz,'tested',tested,'nodes',nodes,'secs',time.time()-t,flush=True)
