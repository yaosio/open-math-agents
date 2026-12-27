import a50_mod3_seed_structured_flats as M
from collections import defaultdict,Counter
import json,sys
dim=int(sys.argv[1]);dualmap=M.span(M.bb);modes=defaultdict(set)
for k,p,q,kb,pb,zc,y0,(a,V) in M.systems(dim):
 zmap=M.span(zc);outstart=q*(p+1)
 Z=a
 for it in range(1<<len(V)):
  if it:Z^=V[(it&-it).bit_length()-1]
  z=[zmap[(Z>>(i*q))&((1<<q)-1)] for i in range(p+1)]
  origin=y0+64*z[0];dirs=[y+64*v for y,v in zip(pb,z[1:])]+[64*v for v in kb]
  bs=M.span(dirs)
  assert origin not in bs
  x=min(M.umap[origin^u] for u in bs)
  # The affine slope of g on C defines the unique coset Q of its annihilator.
  eq=[(v,M.g[origin]^M.g[origin^v])for v in dirs]
  out=M.sol(eq,10);assert out
  v,V2=out;assert len(V2)==10-dim
  Q=tuple(sorted(dualmap[v^u]for u in M.span(V2)))
  modes[Q].add(x)
print('dim',dim,'flats',len(modes),'modes',sum(map(len,modes.values())),'hist',Counter(map(len,modes.values())),flush=True)
json.dump([[Q,sorted(xs)]for Q,xs in sorted(modes.items())],open(f'a50-mod3-seed-structured{dim}-modes.json','w'))
