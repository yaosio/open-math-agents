from pathlib import Path
from itertools import combinations
C=[int(x,2)for x in Path('baseline-198.txt').read_text().split()]
for i in range(11):
 for b in [0,1]:
  X=[(w&((1<<i)-1))|((w>>(i+1))<<i)for w in C if w>>i&1==b]
  assert all(max((x&~y).bit_count(),(y&~x).bit_count())>=2 for x,y in combinations(X,2))
  Path(f'split-{i}-{b}.txt').write_text('\n'.join(f'{x:010b}'for x in X)+'\n')
print('split counts',[(i,sum(w>>i&1==0 for w in C),sum(w>>i&1==1 for w in C))for i in range(11)])
