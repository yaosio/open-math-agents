"""Use full Hamming isometry orbit to instantiate each minimal geometric pattern exactly."""
from projection_union_align import *
import sys
J=json.load(open('/tmp/a373-connected-atlas.json'))
for k in map(int,sys.argv[1:]):
 bad=J[str(k)];allC=set();t=time.monotonic();meta=[]
 for i,W in enumerate(bad):
  ids=np.array([np.array(w)@weights for w in W]);yp=M[:,ids];out=set()
  for off in range(0,len(M),128):
   a=np.sort(T[:,yp[off:off+128]],axis=2).astype(np.uint8).reshape(-1,k)
   # Compact byte strings, no giant Python integer tuples.
   out.update(a[j].tobytes() for j in range(len(a)))
  print(k,i,'placements',len(out),'sec',time.monotonic()-t,flush=True);allC|=out
  meta.append(dict(i=i,representative=W,placements=len(out)))
 json.dump([list(q) for q in sorted(allC)],open(f'/tmp/a373-connected-atlas-k{k}-cuts.json','w'));json.dump(meta,open(f'/tmp/a373-connected-atlas-k{k}-manifest.json','w'),indent=2)
 print(k,'total minimal placements',len(allC),time.monotonic()-t,flush=True)
