import numpy as np,itertools as it
from large_M_sat import W,g,D,O,oreps,oconf
caps=dict(map(lambda l:map(int,l.split()),open('/tmp/a373-D6-adjcap.txt')));rows=[]
rot=lambda a:a[1:]+a[:1];can=lambda a:min(a,rot(a),rot(rot(a)))
for c,line in enumerate(open('/tmp/a373-sixD.txt'),201):
 T=[405+int(x) for x in line.split()];F=sorted({x for t in T for x in (t,g[t],g[g[t]])});ids=[i for i,o in enumerate(O) if len(o)==3 and len(set(W[o[0],:3]))!=2 and can(tuple(W[o[0],:3]))!=(0,1,2) and min(D[o[0],F])>=3]
 adj=[sum(1<<j for j,k in enumerate(ids) if i!=j and not oconf[v,k]) for i,v in enumerate(ids)];best=0
 def mc(P,s):
  global best
  best=max(best,s)
  while P:
   if s+P.bit_count()<=best:return
   x=P&-P;P-=x;mc(P&adj[x.bit_length()-1],s+1)
 mc((1<<len(ids))-1,0);rows.append((c,caps[c],len(ids),best,6+best+6*caps[c]))
from collections import Counter
print('distribution',Counter((b,k,u) for c,b,p,k,u in rows));print('direct excluded',[(c,b,k,u,f) for c,b,p,k,u in rows for f in (1,4,7) if u<(100-f)//3]);open('/tmp/a373-D6-nonMbound.txt','w').write('\n'.join(' '.join(map(str,r)) for r in rows)+'\n')
