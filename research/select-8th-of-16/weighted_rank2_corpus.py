"""Compare corpus-free rank-two projection bounds on exact rank-3 states.
Use all cuts with ≤3 removed keys (no exact oracle use in bounds).
"""
import lzma,random,collections,time
from projection_bound import static,induced
from rank2 import exact_extreme
from fast_projection import cuts
from weighted_rank2 import project_second
rng=random.Random(293)
sample=collections.defaultdict(list);count=collections.Counter()
with lzma.open('upstream-cremer/data/groundtruth_table.tsv.xz','rt') as f:
 for l in f:
  n,k,v,ss,_,__,kind,*_=l.rstrip().split('\t');n,k,v=map(int,(n,k,v))
  if n<7 or k!=3 or kind!='exact':continue
  P=tuple(int(s,16) for s in ss.split(','));count[n]+=1
  if len(sample[n])<100:sample[n].append((P,k,v))
  else:
   j=rng.randrange(count[n])
   if j<100:sample[n][j]=(P,k,v)
t=time.time();stats=collections.Counter()
for n,A in sorted(sample.items()):
 for P,k,v in A:
  orig=static(P,k);ordinary=orig;weighted=orig
  for D,U,S,k2,c in cuts(P,k,3):
   Q=induced(P,S)
   if k2 not in (2,len(Q)-1):continue
   r=exact_extreme(Q,k2)
   ordinary=max(ordinary,r+c)
   r2,w=project_second(P,D,U,S,k2)
   weighted=max(weighted,r2)
  assert orig<=ordinary<=weighted<=v,(P,k,v,orig,ordinary,weighted)
  stats['n']+=1;stats['static exact']+=orig==v;stats['ordinary exact']+=ordinary==v;stats['weighted exact']+=weighted==v;stats['weighted better']+=weighted>ordinary
 print(n,dict(stats),'sec',round(time.time()-t,2),flush=True)
