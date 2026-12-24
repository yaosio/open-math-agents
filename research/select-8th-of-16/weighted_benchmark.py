"""Controlled test against published exact states, never query parent oracle.
Compare fixed/uniform/path-dependent projection, on subset of 600 states.
"""
import lzma,random,collections,time
from projection_bound import static,induced,below,bits
from fast_projection import cuts,known
from rank2 import exact_extreme
from weighted_guard import Weighted
from disk_oracle import normalize

rng=random.Random(27491);SAMPLE=collections.defaultdict(list);count=collections.Counter()
with lzma.open('upstream-cremer/data/groundtruth_table.tsv.xz','rt') as f:
 for line in f:
  n,k,v,ss,_,__,kind,*_=line.rstrip().split('\t');n,k,v=map(int,(n,k,v))
  if n<9 or kind!='exact' or not 3<=k<=n-2:continue
  P=tuple(int(s,16) for s in ss.split(','))
  count[n]+=1
  if len(SAMPLE[n])<40:SAMPLE[n].append((P,k,v))
  else:
   j=rng.randrange(count[n])
   if j<40:SAMPLE[n][j]=(P,k,v)
summary=collections.Counter();t=time.time()
for n,A in sorted(SAMPLE.items()):
 for P,k,v in A:
  base=static(P,k);summary['states']+=1
  if base==v:summary['static exact']+=1;continue
  # Every projection removes at least one element, so no parent oracle.
  C=[]
  for D,U,S,k2,c in cuts(P,k,3):
   Q=induced(P,S);q=exact_extreme(Q,k2)
   if q is None:q=known(Q,k2,True)
   if q is None:continue
   assert q+c<=v
   C.append((q+c,q,D,U,S,k2))
  if any(x[0]==v for x in C):summary['base projection exact']+=1;continue
  summary['base unresolved']+=1
  for b,q,D,U,S,k2 in sorted(C,reverse=True):
   B=below(P)
   cmax=sum(not(P[x]&D) for x in bits(D))+sum(not(B[y]&U) for y in bits(U))
   if q+cmax<v:continue
   W=Weighted(P,D,U,S,k2)
   if W.refute(W.Q,v-1,2):
    summary['weighted exact']+=1
    print('new exact state',n,k,v,'P',P,'cut',D,U,'sub rank',k2,'base',b,'penalty',W.extrema(W.Q),'nodes',W.nodes,flush=True)
    break
  else:summary['still unknown']+=1
 print(n,dict(summary),'seconds',round(time.time()-t,2),flush=True)
print('final',dict(summary),flush=True)
