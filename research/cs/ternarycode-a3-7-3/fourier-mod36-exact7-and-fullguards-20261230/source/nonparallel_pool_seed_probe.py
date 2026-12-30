from itertools import product,combinations,permutations
from pathlib import Path
import tarfile,random
P=list(product(range(3),repeat=3));V=list(product(range(3),repeat=4));I={v:i for i,v in enumerate(V)};W7=list(product(range(3),repeat=7))
Q=[];Z={}
for l in Path('/tmp/a373-nonparallel-perfectpool-compact.meta').read_text().splitlines():
 p,j,z,q=map(int,l.split());Z[p,j]=z
 if p==0:Q.append(q)
assert len(Q)==72
D0=sum(1<<i for i in [0,13,26,32,42,46,61,65,75])
X={tuple(map(int,w)):int(v) for v,w in map(str.split,Path('/tmp/a373-nonparallel-perfectpool-compact.words').read_text().splitlines())}
def choices(z):return [i for i,q in enumerate(Q) if z&q==z]
def fiber(W,c):
 r=[i for i in range(7) if i not in c];T=[tuple(w[j] for j in tuple(c)+tuple(r)) for w in W]
 acc={p:0 for p in P}
 for w in T:acc[w[:3]]|=1<<I[w[3:]]
 ch=[choices(acc[p]) for p in P]
 return T,ch
rows=Path('/tmp/a373-switched-99-codes.txt').read_text().splitlines()[1:]
W=[[W7[x] for x in map(int,rows[i].split())] for i in (26,57,66)]
best=0;hit=None
for i,w in enumerate(W):
 if len(w)!=99 or len(set(w))!=99:continue
 for c in combinations(range(7),3):
  v,ch=fiber(w,c);n=sum(bool(q) for q in ch)
  if n>best:best=n;print('best extendable fibers',best,'sample',i,'projection',c,flush=True)
  if n==27:hit=v;break
 if hit is not None:break
if hit is None:print('no complete perfect-pool seed in',len(W));raise SystemExit
# Normalize one selected word to zero and find tail monomial transform
# sending chosen pool for prefix0 to canonical D0.
origin=hit[0];W=[tuple((a-b)%3 for a,b in zip(w,origin)) for w in hit]
p0=sum(1<<I[w[3:]] for w in W if w[:3]==(0,0,0))
j=choices(p0)[0];assert Q[j]&1
for pi in permutations(range(4)):
 for s in product((1,2),repeat=4):
  def g(v):return tuple(v[pi[i]]*s[i]%3 for i in range(4))
  q=sum(1<<I[g(v)] for i,v in enumerate(V) if Q[j]>>i&1)
  if q==D0:break
 else:continue
 break
else:raise AssertionError('normalization failed')
W=[w[:3]+g(w[3:]) for w in W];assert len(W)==99 and all(hd>=3 for hd in (sum(a!=b for a,b in zip(x,y)) for x,y in combinations(W,2)))
_,ch=fiber(W,(0,1,2));assert all(ch)
ws=set(W);hint=[v if w in ws else -v for w,v in X.items()]
for i,ch0 in enumerate(ch):
 j=Q.index(D0) if i==0 else ch0[0]
 assert j in ch0
 hint.extend(z if q==j else -z for (p,q),z in Z.items() if p==i)
Path('/tmp/a373-nonparallel-perfectpool-compact-phase.txt').write_text(' '.join(map(str,hint))+'\n')
Path('/tmp/a373-nonparallel-perfectpool-seed99.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n')
print('valid99 seed fits all 27 flexible perfect pools; phase ready',len(hint))
