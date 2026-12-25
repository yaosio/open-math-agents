"""Orthogonal polarity graph over PG(2,7); add one vertex to absolute points."""
import itertools,collections
from pathlib import Path
q=7
P=[v for v in itertools.product(range(q),repeat=3)if next((x for x in v if x),0)==1]
assert len(P)==57
E=[(i,j)for i,v in enumerate(P)for j,w in enumerate(P[:i])if sum(a*b for a,b in zip(v,w))%q==0]
abspts=[i for i,v in enumerate(P)if sum(x*x for x in v)%q==0];assert len(abspts)==8
def verify(n,E):
 A=[set()for _ in range(n)]
 for x,y in E:A[x].add(y);A[y].add(x)
 bad=[]
 for x in range(n):
  reach={x}|A[x]|set().union(*(A[y]for y in A[x]))
  bad +=[(x,y)for y in range(x)if y not in reach]
 return collections.Counter(map(len,A)),bad
def save(n,E,path):
 Path(path).write_text(f'{n} {len(E)}\n'+''.join(f'{x} {y}\n'for x,y in E))
d,b=verify(57,E);print('Brown',d,'bad',len(b),'edges',len(E));assert not b
save(57,E,'brown-57.txt')
E2=E+[(57,i)for i in abspts];d,b=verify(58,E2);print('regularized',d,'bad',len(b),'edges',len(E2));assert d=={8:58}
save(58,E2,'seed-58.txt');print('absolute points',abspts,'bad pairs',b)
