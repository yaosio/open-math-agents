"""Align labelled near-extremal graphs by maximal overlap, also test their
reversed, normalized orientation. Union of aligned rule sets is a template,
NOT a necessary restriction for the unrestricted problem."""
import itertools
from pathlib import Path
from rank_sat import BASE,bfs,lit
from prefix_seeds import reverse
def align(A,B,n=7):
 best=None
 for p in itertools.permutations(range(n)):
  C={(2*p[u//2]+u%2,2*p[v//2]+v%2)for u,v in B};k=len(A&C)
  if best is None or k>best[0]:best=(k,C,p)
 return best
def write(name,A):Path(name+'.rules').write_text(''.join(f'{u} {v}\n'for u,v in sorted(A)))
if __name__=='__main__':
 union=set(BASE)
 for i,line in enumerate(Path('lift-high49.txt').read_text().splitlines()):
  B={tuple(map(int,r.split(',')))for r in line.split()};F,g,_=bfs(7,B)
  x=align(BASE,B);y=align(BASE,reverse(B,7,g));k,C,p=max(x,y,key=lambda x:x[0]);print('lift',i,'distance',F[g],'overlap',k)
  union|=C;write(f'paper-lift-{i}',BASE|C);write(f'paper-lift-{i}-both',BASE|x[1]|y[1])
 write('paper-lift-union',union)
 lines=Path('prefix-beam-iso-n7-51.log').read_text().splitlines()
 for i,l in enumerate(lines):
  if not l.startswith('BEST ') or int(l.split()[1])<45:continue
  B={tuple(map(lit,e.split('>')))for e in lines[i+1].split()};F,g,_=bfs(7,B);assert max(F.values())==int(l.split()[1])
  x=align(BASE,B);y=align(BASE,reverse(B,7,g));k,C,p=max(x,y,key=lambda x:x[0]);print('beam',F[g],'overlap',k,'template',len(BASE|C))
  write(f'paper-beam-{F[g]}',BASE|C);union|=C
 write('paper-beam-lift-union',union);print('all union',len(union))
