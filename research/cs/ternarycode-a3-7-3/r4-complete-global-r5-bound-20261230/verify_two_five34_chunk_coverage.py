"""Literal replay of complete 122-seed enumeration's four exact chunks."""
import sys,pathlib,hashlib,itertools,collections
from pathlib import Path
base=Path(sys.argv[1]);root=Path(sys.argv[2]);uniform=(base/'uniform12.txt').read_text().splitlines();assert len(uniform)==122 and len(set(uniform))==122
W=list(itertools.product(range(3),repeat=6));total=0;partial=0
for a,b in [(1,60),(61,80),(81,100),(101,122)]:
 raw=root/f'a373-two-excess34-{a}-{b}-raw.txt'
 if a==1:
  lines=(root/'a373-astra-two-excess34.log').read_text().splitlines()
  rows=[r.split() for r in lines if r.split()[0]=='60'];assert len(rows)==1
 else:
  seed=(root/f'a373-uniform12-{a}-{b}.txt').read_text().splitlines()
  assert seed==uniform[a-1:b]
  rows=[(root/f'a373-two-excess34-{a}-{b}.log').read_text().splitlines()[-1].split()]
  assert int(rows[0][0])==b-a+1
 _,np,nr,_=rows[0];np,nr=int(np),int(nr);partial+=np;n=0
 for l in raw.open():
  A=[W[int(x)] for x in l.split()]
  assert len(A)==len(set(A))==34
  assert min(sum(x!=y for x,y in zip(v,w)) for v,w in itertools.combinations(A,2))>=3
  H=collections.Counter()
  for i,j in itertools.combinations(range(6),2):
   c=collections.Counter((x[i],x[j]) for x in A);assert len(c)==9;H.update(c.values())
  assert set(H)=={3,4,5} and H[5]==2
  n+=1
 assert n==nr,(a,b,n,nr);total+=n
 print(a,b,'partial',np,'raw',n,hashlib.sha256(raw.read_bytes()).hexdigest(),flush=True)
print('COMPLETE 122 seeds',partial,'partials',total,'literal rows PASS')
