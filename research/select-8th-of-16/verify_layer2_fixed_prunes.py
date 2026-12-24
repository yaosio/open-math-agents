"""Independently verify the first dominance pass and the second
projection pass. Native code may suggest a permutation, but every
entry of its mapping is checked explicitly here. These are conditional
transfers: retained lower contracts must still be proved."""
import json,sys,collections,time
from projection_bound import below,bits,induced,static
from rank2 import exact_extreme
from known_quick import normalize
from chronological_dominance import inclusion
def load(path):
 D={}
 for l in open(path):
  i,n,k,v,*P=map(int,l.split());assert n==len(P);assert i not in D;D[i]=(tuple(P),k,v)
 return D
def valid(P,Q,f):
 return f is not None and sorted(f)==list(range(len(P))) and len(P)==len(Q) and all(Q[f[i]]>>f[j]&1 for i,row in enumerate(P) for j in bits(row))
orig=load('root-layer2-fixed-dedup.txt');keep=set();drop={};t=time.monotonic()
for l in open('root-layer2-fixed-dom.txt'):
 tag,*a=l.split();i=int(a[0]);P,k,v=orig[i]
 assert i not in keep and i not in drop
 if tag=='KEEP':
  _,n,j,w,*Q=map(int,a);assert (tuple(Q),j,w)==orig[i] and n==len(Q);keep.add(i)
 else:
  assert tag=='DROP' and a[1]=='VIA';ref=int(a[2]);f=list(map(int,a[3:]));Q,j,w=orig[ref];assert k==j and w>=v and valid(P,Q,f);drop[i]=ref
assert set(orig)==keep|set(drop) and set(drop.values())<=keep
assert keep==set(load('root-layer2-fixed-keep.txt'))
print('VERIFIED dominance',len(orig),'->',len(keep),'sec',round(time.monotonic()-t,1),flush=True)
orig=load('root-layer2-fixed-keep.txt');prior=set();keep=set();maps={}
for l in open('root-layer2-fixed-pruned.txt'):
 tag,*a=l.split();a=list(map(int,a));i=a[0];P,k,v=orig[i];assert i not in prior
 if tag=='KEEP':
  _,n,j,w,*Q=a;assert (tuple(Q),j,w)==orig[i] and n==len(Q);keep.add(i)
 else:
  if tag=='DIRECT':
   _,ref=a;Q,j=normalize(P,k);need=v
  else:
   assert tag=='PROJECT';_,D,U,c,ref=a;B=below(P);full=(1<<len(P))-1
   assert not D&U and not (D|U)&~full
   assert all(not B[x]&~D for x in bits(D)) and all(not P[x]&~U for x in bits(U))
   assert c==sum(not(P[x]&~U)for x in bits(D))+sum(not(B[x]&~D)for x in bits(U))
   Q,j=normalize(induced(P,full&~(D|U)),k-D.bit_count());need=v-c
  if ref==-1:
   ex=exact_extreme(Q,j);assert ex is not None and ex>=need
  elif ref==-2:assert static(Q,j)>=need
  else:
   assert ref in prior;R,h,w=orig[ref];assert h==j and w>=need and len(Q)==len(R)
   f=inclusion(Q,R);rev=False
   if f is None and 2*j==len(Q)+1:
    Q=below(Q);f=inclusion(Q,R);rev=True
   assert valid(Q,R,f),(i,tag,a,Q,j,need,R,h,w,f);maps[i]=[rev,f]
 prior.add(i)
assert prior==set(orig)
json.dump(maps,open('root-layer2-fixed-projection-maps.json','w'),separators=(',',':'))
print('VERIFIED projection+dոմ',len(orig),'->',len(keep),'sec',round(time.monotonic()-t,1),flush=True)
