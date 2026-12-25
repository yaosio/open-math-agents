"""Exact arc consistency for K=1 outsider (all capacity groups must saturate)."""
import sys,json,collections,time
from pathlib import Path
from region_clique_lp import bad,bound
src=sys.argv[1];out=sys.argv[2]
z=json.load(open(src));B=[(set(b['words']),b['alpha'])for b in z['old_blocks']];G=[set(b)for b in z['clique_groups']]
V=set().union(*(W for W,r in B),*G);X=set(range(2048))-V
G.append(X)
adj=[0]*2048
for i in range(2048):
 for j in range(i):
  if bad(i,j):adj[i]|=1<<j;adj[j]|=1<<i
def mask(W):return sum(1<<w for w in W)
st=time.monotonic();initial=len(V|X);round=0
while True:
 round+=1;D=set().union(*(W for W,r in B),*G);remove=set();GM=[mask(W)for W in G];which={v:i for i,W in enumerate(G)for v in W}
 # Every singleton-capacity group must admit a compatible choice.
 for v in D:
  for i,m in enumerate(GM):
   if which.get(v)==i:continue
   if not(m&~adj[v]):remove.add(v);break
 arc=len(remove)
 # Exact rational inherited block covers.
 for W,r in B:
  L=sorted(W);u,cv=bound(L)
  if cv is None:continue
  val,scale,C,weights=cv
  for v in D-remove:
   deleted=sum(1<<i for i,w in enumerate(L)if (adj[v]>>w)&1 or v==w)
   required=r-(v in W)
   ub=val-sum(w for c,w in zip(C,weights)if c&~deleted==0)
   if ub//scale<required:remove.add(v)
 print('round',round,'arc',arc,'total removed',len(remove),'outside left',len(G[-1]-remove),'time',time.monotonic()-st,flush=True)
 if not remove:break
 for W,r in B:W.difference_update(remove)
 for W in G:W.difference_update(remove)
 if not all(G)or any(len(W)<r for W,r in B):print('K1 impossible by capacity',flush=True);break
print('allowed total',sum(len(W)for W,r in B)+sum(map(len,G)),'outside',len(G[-1]),'removed',initial-sum(len(W)for W,r in B)-sum(map(len,G)))
Path(out).write_text(json.dumps({'groups':[{'words':sorted(W),'alpha':r}for W,r in B]+[{'words':sorted(W),'alpha':1}for W in G[:-1]],'outside':sorted(G[-1])},indent=2))
