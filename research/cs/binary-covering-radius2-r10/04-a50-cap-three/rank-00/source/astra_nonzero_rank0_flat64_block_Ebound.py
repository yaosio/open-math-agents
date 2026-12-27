from astra_nonzero_rank0_flat64 import *
from itertools import product
import numpy as np,json
@cache
def subspaces(d):
 S={frozenset({0})};stack=list(S)
 while stack:
  a=stack.pop()
  for v in range(1,1<<d):
   if v in a:continue
   b=a|frozenset(x^v for x in a)
   if b not in S:S.add(b);stack.append(b)
 return sorted((tuple(sorted(x))for x in S))
data=json.load(open('astra-nonzero-rank0-flat64-block-parity.json'))['live'];out=[];live=[];pre=0
@cache
def patterns(n,cell,Yroot):
 out=[]
 em=[inv([202]+[2*v*v-24 for v in Yroot[1:]],j)//8 for j in range(8)]
 for Y in product((1,-3,5,-7),repeat=8):
  wi=[inv(Y,j)for j in range(8)]
  if any(v%4 for v in wi):continue
  W=[v//4 for v in wi]
  if any(abs(w)>s or w%2!=s%2 for w,s in zip(W,n)):continue
  if cell:
   if sum(W[j]*W[j^cell]for j in range(8)if j<(j^cell)):continue
  else:
   if sum(w*w for w in W)not in (44,52):continue
  ee=[inv([2*v*v-24 for v in Y],j)for j in range(8)]
  if any(v%8 for v in ee):continue
  ee=[v//8 for v in ee]
  if any(abs(v)>e or (v-e)%4 for v,e in zip(ee,em)):continue
  Z=[((s-w)//2)&1 for s,w in zip(n,W)]
  mask=Z[0]+sum((Z[1<<j]^Z[0])<<(j+1)for j in range(3))
  if any(Z[j]!=((mask&1)^((j&(mask>>1)).bit_count()%2))for j in range(8)):continue
  out.append((mask,[int(u==mask)for u in range(16)]+[Y.count(v)for v in(1,-3,5,-7)]+[w*w for w in W]))
 return out
for d,D,t,Yroot,cell,ds,S0,y in data:
 R,m,n1,n3,n5,k,O2=t;n=[inv([2*v for v in Yroot],j)//8 for j in range(8)]
 cols=patterns(tuple(n),cell,tuple(Yroot))
 b=[v-Yroot[1:].count(q)for v,q in zip((n1,n3,n5,k),(1,-3,5,-7))]+[64*(s+2*a)-s*s for s,a in zip(n,ds)]
 for S in [S0]:
  # If n=0 or n=2 with a double, centroid vanishes; distinct size2 centroid nonzero.
  bad=False
  for j in range(8):
   vals={((u&1)^((j&(u>>1)).bit_count()%2))for u in S}
   if (n[j]==0 or n[j]==2 and ds[j]==1)and vals!={0}:bad=True;break
   if n[j]==2 and ds[j]==0 and vals=={0}:bad=True;break
  if bad:continue
  counts=[64//len(S)*int(u in S)-int(u==0)for u in range(16)]
  allowed=[c for q,c in cols if counts[q]]
  if any(counts[q]and all(q!=r for r,c in cols)for q in range(16)):pre+=1;continue
  z=cert_group(np.array(allowed).T,counts+b,16)if allowed else(None,-1)
  (out if z else live).append([d,D,t,Yroot,cell,ds,S,z[0]if z else None])
 print(d,D,'ds',ds,'patterns',len(cols),'pre',pre,'out',len(out),'live',len(live),flush=True)
json.dump({'pre':pre,'excluded':out,'live':live},open('astra-nonzero-rank0-flat64-block-Ebound.json','w'))
