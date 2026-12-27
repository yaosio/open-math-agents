import a50_mod3_seed_structured_flats as M
from collections import Counter,defaultdict
import json,sys
G=json.load(open('a50-mod3-seed-shear-generators.json'))
dim=int(sys.argv[1]);dualmap=M.span(M.bb);modes=defaultdict(set);total=old=0;hist=Counter()
def complement(V,S):
 piv={}
 def add(n):
  while n:
   j=n.bit_length()-1
   if j in piv:n^=piv[j]
   else:piv[j]=n;return True
  return False
 for v in V:add(v)
 for v in S:
  assert not add(v),'shear not in homogeneous solution'
 piv={}
 for v in S:add(v)
 W=[]
 for v in V:
  if add(v):W.append(v)
 return W
for k,p,q,kb,pb,zc,y0,(a,V) in M.systems(dim):
 zmap=M.span(zc);K=M.span(kb);proj={v^z:i for i,z in enumerate(zmap)for v in K}
 yref=next((y0^y for y in M.span(pb) if y0^y),0)
 slope=M.slopes.get(yref,0);outstart=q*(p+1)
 S=[sum((proj[s[y]]<<(i*q))|(M.parity(slope&(s[y]^zmap[proj[s[y]]]))<<(outstart+i)) for i,y in enumerate([y0]+pb)) for s in G]
 VV=complement(V,S);old+=1<<len(V);total+=1<<len(VV);hist[len(V),len(VV)]+=1
 Z=a
 for it in range(1<<len(VV)):
  if it:Z^=VV[(it&-it).bit_length()-1]
  z=[zmap[(Z>>(i*q))&((1<<q)-1)]for i in range(p+1)]
  origin=y0+64*z[0];dirs=[y+64*v for y,v in zip(pb,z[1:])]+[64*v for v in kb]
  bs=M.span(dirs);assert origin not in bs
  x=min(M.umap[origin^u]for u in bs)
  eq=[(v,M.g[origin]^M.g[origin^v])for v in dirs]
  out=M.sol(eq,10);assert out
  v,V2=out;assert len(V2)==10-dim
  Q=tuple(sorted(dualmap[v^u]for u in M.span(V2)));modes[Q].add(x)
print('dim',dim,'original modes',old,'shear representatives',total,'distinct representative flats',len(modes),'mode histogram',Counter(map(len,modes.values())),'nullity savings',hist,flush=True)
json.dump([[Q,sorted(xs)]for Q,xs in sorted(modes.items())],open(f'a50-mod3-seed-shear{dim}-modes.json','w'))
