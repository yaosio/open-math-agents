import a50_mod3_seed_structured_flats as M
from collections import Counter
import json,sys
G=json.load(open('a50-mod3-seed-shear-generators.json'));dim=int(sys.argv[1]);keys=set();total=old=0
def complement(V,S):
 piv={}
 def add(n):
  while n:
   j=n.bit_length()-1
   if j in piv:n^=piv[j]
   else:piv[j]=n;return True
  return False
 for v in V:add(v)
 for v in S:assert not add(v)
 piv={}
 for v in S:add(v)
 W=[]
 for v in V:
  if add(v):W.append(v)
 return W
for k,p,q,kb,pb,zc,y0,(a,V) in M.systems(dim):
 zmap=M.span(zc);K=M.span(kb);proj={v^z:i for i,z in enumerate(zmap)for v in K}
 yref=next((y0^y for y in M.span(pb)if y0^y),0);slope=M.slopes.get(yref,0);outstart=q*(p+1)
 S=[sum((proj[s[y]]<<(i*q))|(M.parity(slope&(s[y]^zmap[proj[s[y]]]))<<(outstart+i))for i,y in enumerate([y0]+pb))for s in G]
 VV=complement(V,S);old+=1<<len(V);total+=1<<len(VV)
 Z=a
 for it in range(1<<len(VV)):
  if it:Z^=VV[(it&-it).bit_length()-1]
  z=[zmap[(Z>>(i*q))&((1<<q)-1)]for i in range(p+1)]
  origin=y0+64*z[0];dirs=[y+64*v for y,v in zip(pb,z[1:])]+[64*v for v in kb]
  signed=[M.umap[v]+1024*(M.g[origin]^M.g[origin^v])for v in dirs]
  keys.add(tuple(sorted(M.span(signed))))
print('dim',dim,'original modes',old,'shear modes',total,'distinct signed compact flats',len(keys),flush=True)
with open(f'a50-mod3-seed-compact{dim}-keys.txt','w')as f:
 for K in sorted(keys):print(*K,file=f)
