"""Independent maximum proof by complement hitting-set branch and bound."""
from itertools import product
from pathlib import Path
from functools import lru_cache
P=list(product(range(3),repeat=3));I={p:i for i,p in enumerate(P)}
E={sum(1<<int(i) for i in l.split()[1:]) for l in Path('../scratch-cache/six-prefix-components.log').read_text().splitlines() if l.startswith('bad ')}
assert len(E)==2889
def bits(m):
 while m:
  b=m&-m;m^=b;yield b.bit_length()-1
for a in P:
 f=[I[tuple((x+y)%3 for x,y in zip(p,a))] for p in P]
 assert {sum(1<<f[i] for i in bits(e)) for e in E}==E
# At least 13 chosen => <=14 deletions among 26 free vertices, 0 held.
# Solve minimum hitting set for all obstructions; a disjoint edge lower
# bound is valid even if the greedy packing is not maximum.
E=tuple(sorted(e&~1 for e in E));freq=[sum(e>>i&1 for e in E) for i in range(27)]
calls=0
@lru_cache(maxsize=None)
def visit(deleted,left):
 global calls;calls+=1
 rem=[e for e in E if not e&deleted]
 if not rem:return True
 if not left:return False
 used=0;lb=0
 for e in rem:
  if not used&e:
   used|=e;lb+=1
   if lb>left:return False
 e=min(rem,key=lambda x:(x.bit_count(),-sum(freq[i] for i in bits(x))))
 for i in sorted(bits(e),key=lambda i:-freq[i]):
  if visit(deleted|1<<i,left-1):return True
 return False
assert not visit(0,14)
print('independent anchored >=13 infeasible',calls)
w=59913483
assert w.bit_count()==12 and w&1 and not any((w&e)==e for e in {sum(1<<int(i) for i in l.split()[1:]) for l in Path('../scratch-cache/six-prefix-components.log').read_text().splitlines() if l.startswith('bad ')})
print('max 12 for geometry relaxation')
