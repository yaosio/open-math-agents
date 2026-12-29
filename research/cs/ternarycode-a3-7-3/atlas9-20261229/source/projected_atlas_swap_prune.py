"""Bulk exact local-atlas pruning of one- and two-deletion projected repair neighborhoods."""
from projected_ball_prune2 import *
from pathlib import Path
import sys,json
def atlas_masks():
 for k in [6,7,8,9]:
  fn=Path(f'/tmp/a373-connected-atlas-k{k}-cuts.json')
  yield from (sum(1<<x for x in q) for q in json.load(open(fn)))
def compress(P,depth):
 P=set(P);PM=sum(1<<p for p in P);pairs=[(x,) for x in sorted(P)] if depth==1 else list(combinations(sorted(P),2));allmask=(1<<len(pairs))-1
 D={x:0 for x in P}
 for i,q in enumerate(pairs):
  for x in q:D[x]|=1<<i
 out={};ct=Counter();t=time.monotonic()
 for z in atlas_masks():
  ext=z&~PM;n=ext.bit_count()
  if n>depth+1:continue
  assert n>0,'known99 projection cannot contain an infeasible local pattern'
  rem=z&PM;hit=0
  while rem:
   a=rem&-rem;rem-=a;hit|=D[a.bit_length()-1]
  out[ext]=out.get(ext,allmask)&hit;ct[n]+=1
 print('atlas matched',dict(ct),'keys',len(out),'prep sec',time.monotonic()-t,flush=True)
 return pairs,allmask,out
if __name__=='__main__':
 name=sys.argv[1];coords=tuple(map(int,sys.argv[2]));depth=int(sys.argv[3])
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:W=[tuple(map(int,l)) for l in tar.extractfile(name+'.txt').read().decode().splitlines() if len(l)==7]
 P={ix[tuple(w[i] for i in range(7) if i not in coords)] for w in W};pairs,allmask,A=compress(P,depth);t=time.monotonic()
 if depth==1:
  # Exhaustively account for every packing-surviving candidate (including prior core/solver filtering if available).
  count,D,H=prune(P);R=[];pos={x:i for i,(x,) in enumerate(pairs)}
  for x,y in combinations(sorted(set(range(243))-P),2):
   mask=A.get(1<<x,allmask)&A.get(1<<y,allmask)&A.get((1<<x)|(1<<y),allmask)
   for d in D.get((x,y),P):
    if mask>>pos[d]&1:R.append((d,x,y))
  print('depth1',name,coords,'before',count,'after',len(R),'sec',time.monotonic()-t,flush=True)
  json.dump(R,open(f'/tmp/a373-{name}-{sys.argv[2]}-atlas9-swap1-survivors.json','w'))
 else:
  count,active,R,H,dt=prune2(P,True);tot=0;valid=[]
  for x,y,z,m in R:
   a,b,c=1<<x,1<<y,1<<z
   for h in [a,b,c,a|b,a|c,b|c,a|b|c]:m&=A.get(h,allmask)
   if m:tot+=m.bit_count();valid.append((x,y,z,m))
  print('depth2',name,coords,'before',count,'after',tot,'triples',len(valid),'sec',time.monotonic()-t,flush=True)
  json.dump(dict(count=tot,active=valid),open(f'/tmp/a373-{name}-{sys.argv[2]}-atlas9-swap2-survivors.json','w'))
