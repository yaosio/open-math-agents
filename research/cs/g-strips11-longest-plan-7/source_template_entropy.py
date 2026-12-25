from itertools import combinations
from math import prod
from pathlib import Path
def root(x,k):
 if not x:return 0
 a=1<<((x.bit_length()+k-1)//k)
 while True:
  b=((k-1)*a+x//a**(k-1))//k
  if b>=a:break
  a=b
 assert a**k<=x<(a+1)**k
 return a
S=list(combinations(range(7),4))
for path in sorted(Path('.').glob('source-template-projection-*.txt')):
 n=int(path.stem.split('-')[-1]); H=[list(map(int,l.split())) for l in path.read_text().splitlines()];assert len(H)==35 and all(len(h)==256 for h in H)
 p=Path(f'source-odd-template-{n:03}.txt').read_text().splitlines(); g=int(p[0]); bad=set(tuple(map(int,l.split())) for l in p[1:]);raw=1
 # Row choices: at most one guard polarity for each other variable,
 # or the self-opposite unconditional guard alone.
 for e in range(14):
  raw*=prod(1+sum((2*j+b,e) not in bad for b in range(2)) for j in range(7) if j!=e//2)+((e^1,e) not in bad)
 total=0;surv=0
 for f in range(4**7):
  idx=[sum(((f>>(2*j))&3)<<(2*i) for i,j in enumerate(s))for s in S]
  v=prod(h[i]for h,i in zip(H,idx))
  total+=root(v,10)
  surv+=bool(v)
 print(n,'goal',g,'raw canonical labeled',raw,'local4 upper',total,'ratio',raw/max(total,1),'nonzero flag assignments',surv,flush=True)
