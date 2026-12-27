"""Independent edge-by-edge recursion with direct degree/cost constraints."""
import json,itertools,collections,math,time
D=json.load(open('a49-X5-rank3-odd-parity-verified-rem.json'))
R=json.load(open('a49-X5-sidon-graph-rem.json'))
def check(h):
 E=sum((i+1)**2*v for i,v in enumerate(h))
 cap=(21 if E==98 else 23 if E==102 else 24 if E<=122 or h[3]==1 else 25)-14
 r=[v for v in (5,4,3)for _ in range(h[v-2])];n=len(r)
 deg=[math.comb(v,2) for v in r];adj=[0]*n;cost=[0]*n
 # use weighted high-neighbor budget; light neighbors have zero incremental cost.
 # At every partial step, bound how many remaining high neighbors can be afforded.
 def max_extra(i,candidates):
  m=deg[i]-adj[i].bit_count()
  if r[i]!=5:return min(m,len(candidates))
  budget=cap-cost[i];k=0
  for c in sorted(r[j]-2 for j in candidates):
   if k==m or c>budget:break
   budget-=c;k+=1
  return k
 def possible(done):
  # minimum light needs from each heavy vertex, independent of mutual edge feasibility
  return sum(deg[i]-adj[i].bit_count()-max_extra(i,[j for j in range(i+1 if i in done else 0,n)if j!=i and j not in done and not(adj[i]>>j&1)]) if i not in done else deg[i]-adj[i].bit_count() for i in range(n))<=h[0]
 # Choose r5 first; recursively assign only remaining edges at current vertex.
 nodes=0
 def rec(i,light):
  nonlocal nodes
  nodes+=1
  if light>h[0]:return False
  if i==n:return (h[0]-light)%2==0
  cand=[j for j in range(i+1,n)if adj[j].bit_count()<deg[j] and (r[j]!=5 or cost[j]+r[i]-2<=cap)]
  # strong necessary degree bound using cost on remaining graph,
  # excluding already-decided vertices.
  low=light
  for j in range(i,n):
   available=[k for k in range(i,n)if k!=j and adj[k].bit_count()<deg[k] and (r[k]!=5 or cost[k]+r[j]-2<=cap)]
   low+=deg[j]-adj[j].bit_count()-max_extra(j,available)
  if low>h[0]:return False
  for k in range(min(deg[i]-adj[i].bit_count(),len(cand)),-1,-1):
   for V in itertools.combinations(cand,k):
    z=sum(r[j]-2 for j in V)
    if r[i]==5 and cost[i]+z>cap:continue
    for j in V:adj[i]|=1<<j;adj[j]|=1<<i;cost[i]+=r[j]-2;cost[j]+=r[i]-2
    if rec(i+1,light+deg[i]-adj[i].bit_count()):return True
    for j in V:adj[i]^=1<<j;adj[j]^=1<<i;cost[i]-=r[j]-2;cost[j]-=r[i]-2
  return False
 ans=rec(0,0);return ans,nodes
for S,H in D.items():
 for h in H:
  if h in R[S]:continue
  t=time.monotonic();ok,n=check(h);print(S,h[:4],ok,n,round(time.monotonic()-t,4),flush=True)
