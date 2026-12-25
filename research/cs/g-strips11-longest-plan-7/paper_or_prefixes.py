"""All distinct STATE prefixes of a known optimal/long geodesic.
No commitment to the action identity at a transition."""
from rank_sat import BASE,bfs
from prefix_seeds import reverse
from cube_path_pruning import reverse_dist
from pathlib import Path
def paths(A,n,g,k):
 F,_,_=bfs(n,A);R=reverse_dist(n,A,g);L=F[g]
 P={(0,)}
 for j in range(k):
  Q=set()
  for p in P:
   u=p[-1]
   for i in range(n):
    v=u^(1<<i);e=2*i+(v>>i&1)
    if F.get(v)==j+1 and F[v]+R.get(v,999)==L and any(ee==e and (u>>(q//2)&1)==q%2 for q,ee in A):Q.add(p+(v,))
  P=Q
 return sorted(P)
if __name__=='__main__':
 F,g,_=bfs(7,BASE)
 for name,A in [('fw',BASE),('rev',reverse(BASE,7,g))]:
  for k in (8,10,12,15,20,25):
   P=paths(A,7,g,k);print(name,k,len(P))
   for i,p in enumerate(P):Path(f'or-paper-{name}-{k}-{i}.path').write_text(' '.join(map(str,p))+'\n')
