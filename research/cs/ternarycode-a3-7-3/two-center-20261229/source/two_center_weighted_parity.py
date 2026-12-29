"""Each binary coordinate contributes an equality on every odd cycle containing it."""
import json,sys,itertools
import numpy as np
j=json.load(open(sys.argv[1]));cats=j['cats'];slots=j['slots'];V=[x for k,x,sg in slots]
P=np.array([cats[k][0] for k,x,sg in slots]);S=np.array([cats[k][1] for k,x,sg in slots]);n=len(V)
pc=np.array([i.bit_count() for i in range(16)])
b=np.count_nonzero(P[:,None]!=P[None,:],axis=-1)+pc[S[:,None]|S[None,:]]-3
tri=[]
for i in range(n):
 for k in range(i+1,n):
  if b[i,k]<0:continue
  R=np.arange(k+1,n)
  good=R[(b[i,R]>=0)&(b[k,R]>=0)&(b[i,k]+b[i,R]+b[k,R]<pc[S[i]&S[k]&S[R]])]
  tri.extend(tuple(sorted([V[i],V[k],V[r]])) for r in good)
ordinary=set(map(tuple,json.load(open('/tmp/a373-two-center-xor.json'))['triangles']))
T=set(tri);assert ordinary<=T
print('weighted triangle conflicts',len(T),'new beyond forced XOR',len(T-ordinary),flush=True)
# Group lengths of support overlap and total slack for new triangle patterns.
idx={x:i for i,x in enumerate(V)}
from collections import Counter
h=Counter()
for tr in T-ordinary:
 a,c,d=[idx[x] for x in tr];h[(int(pc[S[a]&S[c]&S[d]]),int(b[a,c]+b[a,d]+b[c,d]))]+=1
print('intersection, slack histogram',h)
json.dump(sorted(T),open('/tmp/a373-weighted-triangles.json','w'))
