"""Independently verify every compression mapping. Lower bounds only
transfer if a referenced retained contract is later proved."""
from projection_bound import below,bits,induced,static
from rank2 import exact_extreme
from disk_oracle import normalize
from forward_lower import same
import sys
orig={}
for l in open(sys.argv[1]):
 i,n,k,v,*p=map(int,l.split());orig[i]=(tuple(p),k,v)
keep=set();eliminated={};prior=set()
for l in open(sys.argv[2]):
 tag,*a=l.split();a=list(map(int,a));i=a[0];p,k,v=orig[i]
 assert i not in prior
 if tag=='KEEP':
  _,n,j,w,*q=a
  assert tuple(q)==p and n==len(p) and j==k and w==v
  keep.add(i)
 else:
  if tag=='PROJECT':
   _,D,U,c,ref=a;B=below(p);full=(1<<len(p))-1
   assert (D&U)==0 and (D|U)&~full==0
   assert all(B[x]&~D==0 for x in bits(D))
   assert all(p[x]&~U==0 for x in bits(U))
   assert c==sum(not(p[x]&~U)for x in bits(D))+sum(not(B[x]&~D)for x in bits(U))
   q,j=normalize(induced(p,full&~(D|U)),k-D.bit_count())
   need=v-c
  else:
   assert tag=='DIRECT';_,ref=a;q,j=normalize(p,k);need=v
  if ref==-1:
   x=exact_extreme(q,j);assert x is not None and x>=need
  elif ref==-2:assert static(q,j)>=need
  else:
   assert ref in prior
   r,h,w=orig[ref];assert w>=need and same(q,j,r,h)
  eliminated[i]=ref
 prior.add(i)
assert prior==set(orig) and len(keep)+len(eliminated)==len(orig)
print('VERIFIED projection compression',len(orig),'->',len(keep),'eliminated',len(eliminated))
