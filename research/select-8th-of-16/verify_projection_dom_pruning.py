"""Independently verify every compression mapping. Lower bounds only
transfer if a referenced retained contract is later proved."""
from projection_bound import below,bits,induced,static
from rank2 import exact_extreme
from disk_oracle import normalize
from forward_lower import same
import sys,json
from collections import Counter

def inclusion(p,q):
 n=len(p);B=below(p);C=below(q);d=[(p[i].bit_count(),B[i].bit_count())for i in range(n)];e=[(q[i].bit_count(),C[i].bit_count())for i in range(n)]
 cand=[[j for j in range(n)if d[i][0]<=e[j][0] and d[i][1]<=e[j][1]]for i in range(n)]
 if any(not a for a in cand):return None
 order=sorted(range(n),key=lambda i:len(cand[i]));f=[-1]*n
 def go(z,used):
  if z==n:return True
  i=order[z]
  for j in cand[i]:
   if used>>j&1:continue
   if any(f[u]>=0 and ((p[i]>>u&1 and not(q[j]>>f[u]&1)) or (p[u]>>i&1 and not(q[f[u]]>>j&1)))for u in order[:z]):continue
   f[i]=j
   if go(z+1,used|(1<<j)):return True
   f[i]=-1
  return False
 if go(0,0):return f
 return None
proofmaps={}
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
   r,h,w=orig[ref];assert w>=need and len(q)==len(r) and j==h
   if not same(q,j,r,h):
    perm=inclusion(q,r);assert perm is not None;assert sorted(perm)==list(range(len(q)))
    assert all(not(q[a]>>b&1) or r[perm[a]]>>perm[b]&1 for a in range(len(q))for b in range(len(q)))
    proofmaps[i]=perm
  eliminated[i]=ref
 prior.add(i)
assert prior==set(orig) and len(keep)+len(eliminated)==len(orig)
json.dump(proofmaps,open('projection-dom-permutations.json','w'))
print('VERIFIED dominance/projection compression',len(orig),'->',len(keep),'eliminated',len(eliminated))
