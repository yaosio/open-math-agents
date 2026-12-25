"""Independent verification of reachability-equivalent slice antichains."""
exec(open('slice_scc_bound_controls.py').read().split('cnt=0;case=0')[0])
from collections import defaultdict
r=Random(1593);path_checks=0;mask_checks=0
for n in (2,3,4):
 m=n-1;N=1<<m
 for _ in range(60):
  base=[{x^(1<<i) for i in range(m) if r.random()<.35} for x in range(N)]
  def mk(k):
   return [a|{x^(1<<i) for i in range(m) if k>>(2*i+1-(x>>i&1))&1} for x,a in enumerate(base)]
  G=[mk(k) for k in range(1<<(2*m))]
  pat=defaultdict(list);rep={}
  for k,g in enumerate(G):
   key=tuple(frozenset(d) for d in dist(g))
   q=next((a for a in pat[key] if a&k==a),None)
   if q is None:pat[key].append(k);q=k
   rep[k]=q;mask_checks+=1
  for _ in range(20):
   a,b=r.randrange(len(G)),r.randrange(len(G));f,r1=r.randrange(1<<N),r.randrange(1<<N)
   def full(a,b):return [set(v)|({x+N} if f>>x&1 else set()) for x,v in enumerate(G[a])]+[{N+y for y in v}|({x} if r1>>x&1 else set()) for x,v in enumerate(G[b])]
   for x,y in zip(dist(full(a,b)),dist(full(rep[a],rep[b]))):
    assert x.keys()==y.keys()
    for z,d in x.items():assert d<=y[z];path_checks+=1
print('PASS',mask_checks,'mask coverage controls;',path_checks,'reachable endpoint inequalities')
