from base_core_uniform import *
from symbolic_buffer_safe import audit as safe
from symbolic_no_private import any_private
from symbolic_attach_sorted import expand_base
from affine_orbit_conflict import signature
from functools import lru_cache
from time import monotonic
@lru_cache(maxsize=200000)
def admissible(T,z):
 if min(z)<0 or sum(z)!=5 or might_core(T)or not safe(T,z):return False
 if not free_template(T):return z==(1,)*5
 return not any_private(T)
def reducebuf(T,z,path,limit):
 if z==(1,)*5:return path
 if limit<=0:return None
 w,P=expand_base(T)
 for a in range(5):
  if z[a]>=1:continue
  for b in range(5):
   if z[b]<=1:continue
   zz=list(z);zz[a]+=1;zz[b]-=1;zz=tuple(zz);delta=(b-a)%5
   for i,x in enumerate(w):
    if any(P[i]):continue
    y=(x+delta)%5;v=w[:i]+(y,)+w[i+1:];V=tuple((x,1,Q)for x,Q in zip(v,P))
    if not admissible(V,zz):continue
    R=reducebuf(V,zz,path+[(V,zz)],limit-1)
    if R is not None:return R
 return None
def solve(n):
 c=base_data(n);D=phases_map(n,c);A=[];missing=[0,3 if n==5 else 4];st=monotonic()
 for ci in missing:
  found=[];count=0
  for s in c['cycles'][ci]:
   x=decode(s,n)[0];z=c['buffers'][s]
   for y in range(5):
    if x==y:continue
    zz=list(z);zz[(x+1)%5]+=1;zz[(y+1)%5]-=1;zz=tuple(zz)
    S,T=edit_template(n,s,D[s],y,n0=17)
    if not admissible(T,zz):continue
    count+=1
    R=reducebuf(T,zz,[(T,zz)],4)
    if R is None:continue
    found.append((s,y,S,z,R))
    if not free_template(R[-1][0]):break
   if found and not free_template(found[-1][-1][-1][0]):break
  print(n,ci,'admissible contacts',count,'to uniform',len(found),'forced endpoints',sum(not free_template(x[-1][-1][0])for x in found),'sec',round(monotonic()-st,3),flush=True)
  if found:
   e=found[-1];A.append((ci,e));print('chosen',e,flush=True)
 return A
if __name__=='__main__':
 A={n:solve(n)for n in(5,7)};json.dump(A,open('base-nonstar-uniform.json','w'),separators=(',',':'))
