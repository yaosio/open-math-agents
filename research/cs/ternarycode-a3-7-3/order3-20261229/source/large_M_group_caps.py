import numpy as np,itertools as it
W=np.array(list(it.product(range(3),repeat=7)),dtype=np.int8);N=len(W);P=np.array([3**i for i in reversed(range(7))]);g=W[:,[1,2,0,4,5,3,6]]@P;D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2)
O=[tuple(sorted({i,g[i],g[g[i]]})) for i in range(N) if i==min(i,g[i],g[g[i]]) and (i==g[i] or D[i,g[i]]>=3)]
pat=list(it.product(range(3),repeat=3));rot=lambda a:a[1:]+a[:1];reps=sorted({min(p,rot(p),rot(rot(p))) for p in pat});group={p:reps.index(min(p,rot(p),rot(rot(p)))) for p in pat};const=[i for i,p in enumerate(reps) if len(set(p))==1]

def max_clique(O):
 n=len(O);adj=[sum(1<<j for j,b in enumerate(O) if i!=j and min(D[a[0],list(b)])>=3) for i,a in enumerate(O)]
 best=0
 def dfs(P,d):
  nonlocal best
  best=max(best,d)
  while P:
   if d+P.bit_count()<=best:return
   w=P&-P;P-=w;i=w.bit_length()-1;dfs(P&adj[i],d+1)
 dfs((1<<n)-1,0); return best

def allconst(O):
 # local constant group: at most 3 fixed words and at most two moving orbits; enumerate exact allowed count pairs.
 S=set();n=len(O);adj=[sum(1<<j for j,b in enumerate(O) if i!=j and min(D[a[0],list(b)])>=3) for i,a in enumerate(O)]
 def dfs(P,f,k):
  S.add((f,k))
  while P:
   w=P&-P;P-=w;i=w.bit_length()-1;dfs(P&adj[i], f+(len(O[i])==1),k+(len(O[i])==3))
 dfs((1<<n)-1,0,0);return S
for i,line in enumerate(open('/tmp/a373-largeM.txt'),1):
 forced=sorted({x for t in [81+int(x) for x in line.split()] for x in (t,g[t],g[g[t]])});S=[o for o in O if min(D[o[0],forced])>=3];
 for axis in (0,3):
  caps=[];choices=[]
  for j,r in enumerate(reps):
   pool=[o for o in S if group[tuple(W[o[0],axis:axis+3])]==j];already=sum(group[tuple(W[x,axis:axis+3])]==j for x in forced)
   if j in const:
    caps.append(-1);choices.append(sorted(allconst(pool)))
   else:
    assert already%3==0
    cap=already//3+max_clique(pool);caps.append(cap);choices.append([])
  print('case',i,'axis',axis,'caps',caps,'constant',[(reps[j],choices[j])for j in const],flush=True)
