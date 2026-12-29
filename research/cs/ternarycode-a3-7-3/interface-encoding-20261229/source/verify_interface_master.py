"""Replay individual conditional clauses and compare pre-pruning on same candidate sets."""
from pair_interface_separator import *
import random
rules=json.load(open('/tmp/a373-interface-master-rules.json'))
random.seed(20261229)
for a,b,q,m in random.sample(rules,400):
 sel=close(q);x=D[a][0];y=D[b][0 if a!=b else 1];assert x in sel and y in sel and x!=y
 A=pool(x)[0]
 for B in pool(y):
  if any(B[i+3]!=1 and B[i+3] and not A[i+3] for i in range(4)):continue
  if sum(u!=v for u,v in zip(A,B))<3:continue
  z=sum(1<<i for i in range(4) if A[i+3] and B[i+3] and A[i+3]!=B[i+3])
  if m>>z&1:continue
  v,n,s=solve(sel,False,100000,{x:A,y:B});assert v is False,(a,b,q,m,z,v)
print('400 independently sampled conditional masks verified',flush=True)
T=[(a,b,set(q),m) for a,b,q,m in rules]
from time import monotonic
data=[]
for f in ['localmaster','localmaster-more','incremental','phase','phase2','phase3']:
 data+=json.load(open('/tmp/a373-'+f+'-manifest.json'))
t=monotonic();cnt=0;ns=0
for i,r in enumerate(data):
 s=set(r['selected']);masks={}
 for a,b,q,m in T:
  if q<=s:
   k=(a,b);v=masks.get(k,65535)&m;masks[k]=v
   if not v:cnt+=1;break
 else:ns+=1
print('interface detected',cnt,'of',len(data),'elapsed',monotonic()-t,flush=True)
