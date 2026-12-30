"""Try smaller globally forbidden partial sets by branching on precisely
the newly uncovered vertices of a checked dual. A 100-code containing
the smaller set must select at least one deficient available vertex.
If every such conditional child has a dual of cost <100, the parent
is excluded even when its own fractional LP optimum exceeds 100."""
import sys,json
from pathlib import Path
from global_unrestricted_tetra_anticode_dual import du,blocked,bits
R=json.load(open(sys.argv[1]));out=[]
for j in map(int,sys.argv[3:]):
 r=R[j];S=r['words'];D=sum(1<<v for v in r['deficient'])
 A=[]
 for w in S:
  Q=[v for v in S if v!=w];N=list(bits(D&~blocked(Q)));A.append((len(N),w,N,Q))
 for count,w,N,Q in sorted(A)[:5]:
  print('TRY',j,len(Q),'delete',w,'branches',count,flush=True);ys=[];bad=[]
  for v in N:
   if v in Q:bad.append(v);continue
   t,_,b=du(Q+[v])
   if t is None:bad.append(v)
   else:ys.append(dict(vertex=v,certificate=t))
  print('DONE',j,w,'closed',len(ys),'open',bad,flush=True)
  if not bad:
   out.append(dict(words=Q,previous=r,deleted=w,children=ys));Path(sys.argv[2]).write_text(json.dumps(out));print('NEW FORBIDDEN CORE',j,len(Q),flush=True);break
 if not out:Path(sys.argv[2]).write_text('[]')
