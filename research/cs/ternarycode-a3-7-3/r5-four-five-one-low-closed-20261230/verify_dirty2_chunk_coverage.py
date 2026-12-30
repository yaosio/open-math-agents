"""Exact seed coverage and literal validation, full DD2 34-word catalogue."""
import pathlib,sys,itertools,collections,hashlib
base=pathlib.Path(sys.argv[1]);root=pathlib.Path(sys.argv[2]);out=pathlib.Path(sys.argv[3])
U=(base/'uniform12.txt').read_text().splitlines();assert len(U)==122
W=list(itertools.product(range(3),repeat=6))
chunks=[(1,40,'a373-section-34-five2-low1-1-40','a373-section-34-five2-low1',122),(41,80,'a373-section-34-five2-low1-41-80','a373-section-34-five2-low1-41-80',80),(81,100,'a373-section-34-five2-low1-81-100','a373-section-34-five2-low1-81-122',122),(101,122,'a373-section-34-five2-low1-101-122','a373-section-34-five2-low1-101-122',122)]
assert [i for a,b,*_ in chunks for i in range(a,b+1)]==list(range(1,123))
totalraw=partials=0
with out.open('w') as f:
 for a,b,raw,log,parent in chunks:
  if a!=1:assert (root/f'a373-dirty2-uniform12-{a}-{parent}.txt').read_text().splitlines()==U[a-1:parent]
  rows=[l.split() for l in (root/(log+'.log')).read_text().splitlines() if l.split() and l.split()[0]==str(b-a+1)]
  assert rows,(a,b,'not completed')
  _,p,n,sec=rows[-1];p,n=int(p),int(n);partials+=p
  rawfile=root/(raw+'-raw.txt');n0=0
  for l in rawfile.open():
   A=[W[int(x)] for x in l.split()];assert len(A)==len(set(A))==34
   assert min(sum(x!=y for x,y in zip(v,w)) for v,w in itertools.combinations(A,2))>=3
   H=collections.Counter()
   for i,j in itertools.combinations(range(6),2):
    C=collections.Counter((x[i],x[j]) for x in A);assert len(C)==9;H.update(C.values())
   assert set(H)=={2,3,4,5} and H[5]==2 and H[2]==1
   f.write(l.strip()+'\n');n0+=1
  assert n==n0,(a,b,n,n0);totalraw+=n0
  print(a,b,'tested partials',p,'raw',n0,hashlib.sha256(rawfile.read_bytes()).hexdigest(),flush=True)
print('COMPLETE 122 seeds',partials,'partials',totalraw,'literal rows')
