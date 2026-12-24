from adaptive_charge_probe import *
from fast_projection import cuts
from known_quick import known
from static_quick import static
from projection_bound import induced
G=json.load(gzip.open(sys.argv[1],'rt'));rng=random.Random(16);N=int(sys.argv[2]);A=[r for _,_,r in G['nodes'] if r['rule'][0]=='branch'];stats=collections.Counter();examples=[];t=time.monotonic()
for r in rng.sample(A,min(N,len(A))):
 P=tuple(r['P']);k=r['k'];v=r['b']+1;hit=False;improved=False
 for D,U,S,j,c in cuts(P,k,4):
  if not D or not U:continue
  a,b=charges(P,D,U,k)
  if b<=a:continue
  stats['improved cuts']+=1;stats['extra']+=b-a
  Q=induced(P,S)
  z=known(Q,j)
  if z is None:z=static(Q,j)
  if z+a<v-1<=z+b:
   stats['newly tight cuts']+=1
  if z+a<v<=z+b:
   stats['newly closed cuts']+=1;hit=True
   if len(examples)<10:examples.append((P,k,v,D,U,a,b,Q,j,z))
  improved=True
 stats['states']+=1
 if improved:stats['improved states']+=1
 if hit:stats['newly closed states']+=1
print(dict(stats),'sec',round(time.monotonic()-t,2));print('examples',examples)
