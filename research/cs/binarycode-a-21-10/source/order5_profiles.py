from itertools import product,combinations
from collections import Counter
F=[(0,3,5),(0,3,12),(0,3,13)]
def fixedok(a,f):
 d=sum(5-a[j] if f>>j&1 else a[j] for j in range(4))
 return d+(d&1)>=10

def compatible(a,b):
 d=sum(5*(x+y)-2*x*y for x,y in zip(a,b));p=(sum(a)^sum(b))&1
 return d+5*p>=50

def clique(P,k):
 adj=[]
 for i,a in enumerate(P):adj.append(sum(1<<j for j,b in enumerate(P) if i!=j and compatible(a,b)))
 nodes=0;best=[]
 def dfs(mask,cur):
  nonlocal nodes,best
  nodes+=1
  if len(cur)>len(best):best=cur.copy()
  if len(cur)>=k:return True
  while mask.bit_count()+len(cur)>=k:
   i=(mask&-mask).bit_length()-1;mask^=1<<i
   if dfs(mask&adj[i],cur+[i]):return True
  return False
 ok=dfs((1<<len(P))-1,[])
 return ok,nodes,[P[i] for i in best],adj
for f in F:
 P=[a for a in product(range(6),repeat=4) if sum(x*(5-x) for x in a)>=20 and all(fixedok(a,j) for j in f)]
 ok,nodes,best,adj=clique(P,8)
 print(f,'profiles',len(P),'edges',sum(x.bit_count() for x in adj)//2,'has8',ok,'nodes',nodes,'sample',best,flush=True)
 # iteratively remove all profiles that cannot be in an 8-clique via k-core.
 S=(1<<len(P))-1
 while True:
  T=sum(1<<i for i in range(len(P)) if S>>i&1 and (adj[i]&S).bit_count()>=7)
  if T==S:break
  S=T
 print('core profiles',S.bit_count())
