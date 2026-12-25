"""Exact labeled 7-graph union of certified fixed-core saturation families.
Per effect map each possible pair of enabled-source masks to a bitset of
covering core families. Intersect those bitsets across the 12 core effects."""
exec(open('core_reach_saturation.py').read().split('for f in sys.argv[1:]:')[0])
from collections import defaultdict
from itertools import combinations
import re,time
A0=[tuple(sorted(tuple(map(int,l.split()))for l in Path(f).read_text().splitlines()))for f in ['edge39.rules','edge39-alt.rules','beam39.rules']]
cores=set(c for A in A0 for i in range(3)for c in combinations(A,len(A)-i))-set(A0)
cores=sorted(cores,key=lambda a:(-len(a),a))
idx=set(int(m[1])for m in re.finditer(r'^(\d+) EXACT ',Path('slice-scc-core-k2.log').read_text(),re.M))
A=A0+[cores[j]for j in sorted(idx)]
print('certified cores',len(A),'additional ranks',len(idx),flush=True)
rows=[defaultdict(int)for _ in range(2*n)]
t0=time.monotonic()
for j,a in enumerate(A):
 g=graph(a);R=reach(g)
 for e in range(2*n):
  full=T[e^1];allowed=sum(1<<x for x in range(N)if full>>x&1 and R[x]>>(x^(1<<(e//2)))&1)
  ps=[i for i in range(n)if i!=e//2]
  opts={full}
  for z in product(range(3),repeat=n-1):
   q=0
   for i,k in zip(ps,z):
    if k:q|=T[2*i+k-1]
   opts.add(q&full)
  for o in opts:
   if (o&g[e])==g[e] and (o&allowed)==o:
    for k in ((o,o),(full,o),(o,full),(full,full)):rows[e][k]|=1<<j
groups=[]
for e,row in enumerate(rows):
 h=defaultdict(int)
 for mask in row.values():h[mask]+=1
 groups.append((e,h))
groups.sort(key=lambda z:len(z[1]))
D={(1<<len(A))-1:1}
for e,H in groups:
 Z=defaultdict(int)
 for a,v in D.items():
  for b,u in H.items():
   if a&b:Z[a&b]+=u*v
 D=Z;print('effect',e,'row classes',len(H),'intersection states',len(D),'secs',time.monotonic()-t0,flush=True)
 if len(D)>2_000_000:print('CAP no union count');sys.exit()
print('EXACT union labeled seven-variable graphs',sum(D.values())*730**2,'all labeled',730**14,'seconds',time.monotonic()-t0)
