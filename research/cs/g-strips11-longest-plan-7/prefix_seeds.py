"""Generate all DISTINCT selected action sets at a fixed depth along a longest
geodesic of an input graph; do not enumerate the many equivalent action words.
Reverse and complement endpoints for another orientation."""
from rank_sat import BASE,bfs
from cube_path_pruning import reverse_dist
from pathlib import Path
import argparse
def reverse(A,n,g):
 # Reverse graph, translate former goal to 0 by XOR.
 def rename(p):return p^((g>>(p//2))&1)
 return {(rename(p if p//2!=e//2 else p^1),rename(e^1)) for p,e in A}
def seeds(A,n,depth,g=None):
 F,far,_=bfs(n,A);g=far if g is None else g;R=reverse_dist(n,A,g);L=F[g]
 ss={(0,frozenset())}
 for i in range(depth):
  z=set()
  for u,B in ss:
   for p,e in sorted(A):
    if (u>>(p//2)&1)!=p%2 or (u>>(e//2)&1)==e%2:continue
    v=u^(1<<(e//2))
    if F.get(v)==i+1 and F[v]+R.get(v,999)==L:z.add((v,B|{(p,e)}))
  ss=z
 # remove exact subset dominated seeds at each x
 return sorted((u,tuple(sorted(B))) for u,B in ss if not any(v==u and C<B for v,C in ss))
if __name__=='__main__':
 F,g,_=bfs(7,BASE);rev=reverse(BASE,7,g);F2,_,_=bfs(7,rev);assert F2[g]==F[g]==50
 for name,A in [('fw',BASE),('rev',rev)]:
  for t in [10,12,15,20,25]:
   ss=seeds(A,7,t,g)
   print(name,t,len(ss))
   for j,(x,B) in enumerate(ss):Path(f'paper-{name}-{t}-{j}.seed').write_text(f'{t} {x}\n'+''.join(f'{p} {e}\n'for p,e in B))
