from itertools import combinations
from adaptive_charge_probe import *
from fast_projection import cuts
from known_quick import known
from static_quick import static
from projection_bound import induced,add
from symmetric_prefix_certificate import eligible_extra
G=json.load(gzip.open(sys.argv[1],'rt'));rng=random.Random(16);N=int(sys.argv[2]);A=[r for _,_,r in G['nodes'] if r['rule'][0]=='branch'];stats=collections.Counter();examples=[];t=time.monotonic()
for r in rng.sample(A,min(N,len(A))):
 P=tuple(r['P']);k=r['k'];budget=r['b'];B=below(P)
 # unordered twin representatives have globally interchangeable outcomes.
 cls=[(P[x],B[x])for x in range(len(P))]
 pairs={tuple(sorted((cls[x],cls[y]))):(x,y) for x,y in combinations(range(len(P)),2) if not(P[x]|B[x])>>y&1}
 refs={}
 for row in r['rule'][1]:
  _,x,y,*_=row
  refs[tuple(sorted((cls[x],cls[y])))]=json.dumps(row[-1],separators=(',',':'))
 best=0;best_count=0;bestcut=None
 for D,U,S,j,c in cuts(P,k,4):
  if not D or not U:continue
  a,z=charges(P,D,U,k)
  if z<=a:continue
  Q=induced(P,S);v=known(Q,j)
  if v is None:v=static(Q,j)
  if v+a>=budget or v+z!=budget:continue
  X=sum(1<<x for x in bits(D) if not P[x]&D)
  Y=sum(1<<y for y in bits(U) if not B[y]&U)
  # A single lower proof Q suffices for all eligible extra comparisons.
  cover={g for g,(x,y)in pairs.items() if eligible_extra(x,y,D,U,S,X,Y)}
  old={refs[g]for g in cover if g in refs};remaining={refs[g]for g in pairs if g not in cover and g in refs}
  gain=len(old-remaining)-1
  if gain>best:best=gain;best_count=len(cover);bestcut=(D,U,a,z,v)
 if best>0:
  stats['states with dependency savings']+=1;stats['saved reference count']+=best;stats['covered pairs']+=best_count
  if len(examples)<10:examples.append((P,k,budget,best,best_count,bestcut))
 stats['states']+=1
print(dict(stats),'sec',round(time.monotonic()-t,2));print('examples',examples)
