"""Check each raw lower contract has a representative with at least the
requested lower bound, via an explicit checked relation embedding.
Candidate retrieval is native only; all bit relations are rechecked."""
import sys,time,collections,gzip,json
from known_quick import normalize,hashp,same
from chronological_dominance import inclusion
from projection_bound import below,bits
source,target,out=sys.argv[1:]
db=collections.defaultdict(list)
for l in open(target):
 i,n,k,v,*P=map(int,l.split());P,k=normalize(tuple(P),k);db[hashp(P,k)].append((i,P,k,v))
t=time.monotonic();stats=collections.Counter()
with gzip.open(out,'wt',compresslevel=3)as f:
 for count,l in enumerate(open(source)):
  i,n,k,v,*P=map(int,l.split());P,k=normalize(tuple(P),k)
  for j,Q,h,w in db.get(hashp(P,k),()):
   if h!=k or w<v or len(P)!=len(Q):continue
   if sum(x.bit_count()for x in P)!=sum(x.bit_count()for x in Q):continue
   perm=inclusion(P,Q);rev=False
   if perm is None and 2*k==len(P)+1:perm=inclusion(below(P),Q);rev=True
   R=below(P)if rev else P
   if perm is not None:
    assert sorted(perm)==list(range(len(P))) and all(Q[perm[x]]>>perm[y]&1 for x,row in enumerate(R)for y in bits(row))
    f.write(json.dumps([i,j,rev,perm],separators=(',',':'))+'\n');stats['verified']+=1;break
  else:raise ValueError(('missing representative',i,P,k,v))
  if (count+1)%100000==0:print('checked',count+1,'sec',round(time.monotonic()-t,1),flush=True)
print('VERIFIED exact dedup',stats,'sec',round(time.monotonic()-t,1),flush=True)
