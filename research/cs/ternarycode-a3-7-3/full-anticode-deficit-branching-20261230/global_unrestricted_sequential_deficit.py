"""Sequential singleton exclusions: given a partial set Q, any
conditional child Q+v whose rank dual excludes 100 proves v absent.
Reuse that absence in the next child. Stop when parent LP closes.
Each step checked using only earlier proved exclusions."""
import json,sys
from pathlib import Path
from global_unrestricted_tetra_exclusion_dual import du,blocked,bits
R=json.load(open(sys.argv[1]));out=[]
for j in map(int,sys.argv[3:]):
 r=R[j];S=r['words'];D=sum(1<<v for v in r['deficient'])
 A=[]
 for w in S:
  Q=[v for v in S if v!=w];N=list(bits(D&~blocked(Q)));A.append((len(N),w,N,Q))
 for count,w,N,Q in sorted(A)[:3]:
  print('TRY',j,len(Q),'delete',w,'branches',count,flush=True);ys=[];E=[];left=N[:]
  for turn in range(4):
   change=False;rest=[]
   for v in left:
    t,_,b=du(Q+[v],E=E)
    if t is None:rest.append(v)
    else:
     ys.append(dict(vertex=v,certificate=t));E.append(v);change=True
   t,_,b=du(Q,E=E);print('ROUND',turn,'excluded',len(E),'remaining',rest,'parent LP',b,flush=True)
   if t is not None:
    out.append(dict(words=Q,previous=r,deleted=w,steps=ys,conclusion=t));Path(sys.argv[2]).write_text(json.dumps(out));print('NEW SEQUENTIAL FORBIDDEN CORE',j,len(Q),flush=True);break
   if not change:break
   left=rest
  if t is not None:break
Path(sys.argv[2]).write_text(json.dumps(out))
