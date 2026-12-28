# Use incompatible base-vertex matchings as targets for cluster/twin gadgets.
from pathlib import Path
from extend_order_types import base
p=Path(__file__).resolve().parent.parent
exec((p/'source/twin_search.py').read_text().split('t=time.perf_counter()')[0])
def clone_all(P,counts,seed):
 rng=random.Random(seed);scale=10**8;Q=[(x*scale,y*scale) for x,y in P]
 for i,k in enumerate(counts,3):
  x,y=Q[i]
  for _ in range(k-1):
   for tries in range(10000):
    q=(x+rng.randrange(-3000,3001),y+rng.randrange(-3000,3001))
    if q not in Q and all(orient(a,b,q) for a,b in itertools.combinations(Q,2)):
     Q.append(q);break
   else:raise RuntimeError('gp')
 return Q
t=time.perf_counter()
for bi,bj in [(0,55198),(997,52275),(31938,55198)]:
 P0=normalize(base(bi));Q0=normalize(base(bj))
 # geom normalizes again but keeps hull start lex identical and interiors order.
 bad=[]
 for i in range(3,9):
  for j in range(3,9):
   ok,*_=sat_compat(P0,Q0,budget=50000,local_faces=True,fixed={i:j})
   if ok is False:bad.append((i,j))
 print('base',bi,bj,'incompatible marked interior pairs',len(bad),'of36',flush=True)
 for n in [15,21]:
  fan=tests=hits=unk=0
  for ix,(i,j) in enumerate(bad[:12]):
   P=clone(P0,i,n-9,100+i+17*n)
   Q=clone(Q0,j,n-9,200+j+17*n)
   if fan_possible(P,Q):fan+=1;continue
   root=not bool(roottypes(P)&roottypes(Q))
   ok,dt,stats,model=sat_compat(P,Q,budget=50000,forbid_fan=True,forbid_root=root,local_faces=True)
   tests+=1
   if ok is None:unk+=1;print('unknown',n,i,j,dt,flush=True)
   elif ok is False:
    full=sat_compat(P,Q,budget=300000,local_faces=True)
    print('possible disjoint',bi,bj,n,i,j,dt,'full',full[:3],flush=True)
    if full[0] is False:
     (p/'twin_counterexample.json').write_text(json.dumps({'P':P,'Q':Q}));raise SystemExit
    if full[0] is None:unk+=1
    else:hits+=1
   else:hits+=1
   if time.perf_counter()-t>150:break
  print('target',n,'fan',fan,'tests',tests,'compatible',hits,'unknown',unk,'elapsed',time.perf_counter()-t,flush=True)
  if time.perf_counter()-t>150:break
 if time.perf_counter()-t>150:break
 # Label original clusters by different sizes, with a permutation forcing a
 # base-incompatible mapping if the abstract graph were required to identify them.
 if bad:
  i,j=bad[0];counts=list(range(1,7));counts2=counts[:];counts2[i-3],counts2[j-3]=counts2[j-3],counts2[i-3]
  P=clone_all(P0,counts,876);Q=clone_all(Q0,counts2,765)
  if fan_possible(P,Q):print('multicluster fan compatible',len(P),flush=True)
  else:
   root=not bool(roottypes(P)&roottypes(Q))
   z=sat_compat(P,Q,budget=80000,local_faces=True,forbid_fan=True,forbid_root=root)
   print('multicluster',len(P),z[:3],flush=True)
