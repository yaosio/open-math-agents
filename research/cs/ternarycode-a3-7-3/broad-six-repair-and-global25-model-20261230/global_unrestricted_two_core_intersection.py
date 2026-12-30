"""Combine two verified global (k+1)-cores with overlap k. Under their
intersection both difference words are excluded automatically. Try
more sequential exact rank exclusions using that seed proof."""
import json,sys
from pathlib import Path
from global_unrestricted_tetra_exclusion_dual import du,blocked,bits
B=json.load(open(sys.argv[1]));A=json.load(open(sys.argv[2]));out=[]
for x in B:
 for y in A:
  X=set(x['words']);Y=set(y['words']);Q=sorted(X&Y);E=sorted(X^Y)
  if len(X)!=25 or len(Y)!=25 or len(Q)!=24 or len(E)!=2:continue
  # Prior unconditional dual is a sound guide, not an assumed new exclusion.
  D=set(x['previous']['deficient'])|set(y['previous']['deficient'])
  left=sorted(v for v in D if v not in E and v not in Q and not(blocked(Q)>>v&1))
  print('INTERSECTION',len(Q),'known excludes',E,'candidate excludes',len(left),flush=True)
  initial=E[:];ys=[]
  for turn in range(5):
   change=False;rest=[]
   for v in left:
    t,_,b=du(Q+[v],E=E)
    if t is None:rest.append(v)
    else:ys.append(dict(vertex=v,certificate=t));E.append(v);change=True
   t,_,b=du(Q,E=E);print('ROUND',turn,'total excludes',len(E),'unclosed',rest,'parent LP',b,flush=True)
   if t is not None:
    out.append(dict(words=Q,initial=initial,parents=[X and sorted(X),Y and sorted(Y)],steps=ys,conclusion=t));print('NEW FORBIDDEN24',len(Q),flush=True);break
   if not change:break
   left=rest
Path(sys.argv[3]).write_text(json.dumps(out))
