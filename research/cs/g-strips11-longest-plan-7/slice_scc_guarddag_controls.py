"""Independently validate quotient weighted bound and guard antichain dominance."""
from random import Random
from collections import deque,defaultdict
# load definitions without running previous module driver
exec(open('slice_scc_bound_controls.py').read().split('cnt=0;case=0')[0])
r=Random(99117);checks=0;quotientchecks=0;dominance=0
for n in (2,3,4,5):
 for _ in range(200):
  N=1<<(n-1);m=n-1
  A,B=[{x^(1<<i) for i in range(m) if r.random()<.45} for x in range(N)],[{x^(1<<i) for i in range(m) if r.random()<.45} for x in range(N)]
  C,ca,wa,adja=scc(A);D,cb,wb,adjb=scc(B)
  edges=sorted(set((ca[x],len(C)+cb[x]) for x in range(N)));w=wa+wb
  P=defaultdict(set)
  for z in range(3**m):
   g=0
   for i in range(m):
    q=z%3;z//=3
    if q:g|=sum(1<<x for x in range(N) if (x>>i&1)==q-1)
   P[frozenset((ca[x],len(C)+cb[x]) for x in range(N) if g>>x&1)].add(g)
  P[frozenset(edges)].add((1<<N)-1)
  M={k:[g for g in gs if not any(h!=g and g&h==h for h in gs)] for k,gs in P.items()}
  for k,gs in P.items():
   for g in gs:assert any(g&h==h for h in M[k]);dominance+=1
  def full(f,b):
   return [set(v)|({x+N} if f>>x&1 else set()) for x,v in enumerate(A)]+[{y+N for y in v}|({x} if b>>x&1 else set()) for x,v in enumerate(B)]
  da,db=dist(A),dist(B);ec=[max(da[x][y] for y in C[ca[x]]) for x in range(N)]+[max(db[x][y] for y in D[cb[x]]) for x in range(N)]
  for _ in range(20):
   k,l=r.choice(list(P)),r.choice(list(P));f=r.choice(list(P[k]));b=r.choice(list(P[l]))
   ff=next(g for g in M[k] if f&g==g);bb=next(g for g in M[l] if b&g==g)
   X=dist(full(f,b));Y=dist(full(ff,bb))
   E=[set(x) for x in adja]+[{len(C)+y for y in x} for x in adjb]
   for x,y in k:E[x].add(y)
   for x,y in l:E[y].add(x)
   SC,scid,_,sad=scc(E);sw=[sum(w[j]for j in g)for g in SC];SD={}
   def go(i):
    if i not in SD:SD[i]=sw[i]+max((go(j)for j in sad[i]),default=0)
    return SD[i]
   guard_dag=max(go(i)for i in range(len(SC)))-1
   Nq=len(w);U=[[1000]*Nq for i in range(Nq)]
   for i,row in enumerate(U):
    row[i]=0
    for j in E[i]:row[j]=w[i]
   for t in range(Nq):
    for i in range(Nq):
     for j in range(Nq):U[i][j]=min(U[i][j],U[i][t]+U[t][j])
   ci=lambda x:ca[x] if x<N else len(C)+cb[x-N]
   for s,(x,y) in enumerate(zip(X,Y)):
    assert x.keys()==y.keys()
    for t,d in x.items():
     assert d<=y[t]<=U[ci(s)][ci(t)]+w[ci(t)]-1
     z=ec[s] if ci(s)==ci(t) else U[ci(s)][ci(t)]+w[ci(t)]-w[ci(s)]+ec[s]
     assert y[t]<=z and y[t]<=guard_dag;checks+=1
   quotientchecks+=1
print('PASS',dominance,'guard coverage controls;',quotientchecks,'random paired guards;',checks,'reachable endpoint inequalities')
