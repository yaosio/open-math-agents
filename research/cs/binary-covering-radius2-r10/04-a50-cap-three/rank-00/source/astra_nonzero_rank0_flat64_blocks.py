from astra_nonzero_rank0_flat64 import *
from itertools import product
from math import comb
data=json.load(open('astra-nonzero-rank0-flat64.json'))['live'];out=[];live=[]
for d,D,t,Yroot,cell,y in data:
 R,m,n1,n3,n5,k,O2=t;n=[inv([2*v for v in Yroot],j)//8 for j in range(8)]
 cols=[]
 for Y in product((1,-3,5,-7),repeat=8):
  W=[inv(Y,j)for j in range(8)]
  if any(v%4 for v in W):continue
  W=[v//4 for v in W]
  if any(abs(w)>s or w%2!=s%2 for w,s in zip(W,n)):continue
  if cell:
   if sum(W[j]*W[j^cell]for j in range(8)if j<(j^cell)):continue
  else:
   if sum(w*w for w in W)not in (44,52):continue
  cols.append([1]+[Y.count(v)for v in(1,-3,5,-7)]+[w*w for w in W])
 # select which quotient cells contain the d+1 projected doubled positions (multiset occupancy2).
 for ds in product(*(range(min(d+1,s//2)+1)for s in n)):
  if sum(ds)!=d+1:continue
  b=[63]+[v-Yroot[1:].count(q)for v,q in zip((n1,n3,n5,k),(1,-3,5,-7))]+[64*(s+2*a)-s*s for s,a in zip(n,ds)]
  if min(b)<0:continue
  y=cert_group(np.array(cols).T,b,1)if cols else (None,-1)
  (out if y else live).append([d,D,t,Yroot,cell,ds,y[0]if y else None])
 print(d,D,t[:2],cell,'cols',len(cols),'out',len(out),'live',len(live),flush=True)
json.dump({'excluded':out,'live':live},open('astra-nonzero-rank0-flat64-blocks.json','w'))
