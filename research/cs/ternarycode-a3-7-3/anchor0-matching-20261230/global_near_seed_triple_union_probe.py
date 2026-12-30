"""Constructive triples of distinct near-code sets, prioritizing diverse
union sizes and newest seeds. Positive witness directly checked; negative
solver status exploratory until independent proof replay.
"""
from pathlib import Path
import itertools as I,sys,subprocess,json,time,random
F=[Path(x) for x in sys.argv[2:]];S=[set(map(int,p.read_text().split())) for p in F];W=list(I.product(range(3),repeat=7));d=lambda a,b:sum(u!=v for u,v in zip(W[a],W[b]))
new=[i for i,p in enumerate(F) if '271' in p.name];Q={}
for ids in I.combinations(range(len(S)),3):
 if not any(i in new for i in ids):continue
 V=tuple(sorted(set().union(*(S[i] for i in ids))))
 if len(V)>255:continue
 Q.setdefault(V,ids)
rng=random.Random(271);bins={}
for V,ids in Q.items():bins.setdefault(len(V)//20,[]).append((V,ids))
for arr in bins.values():rng.shuffle(arr)
order=[]
while any(bins.values()):
 for k,arr in sorted(bins.items()):
  if arr:order.append(arr.pop())
R=[];start=time.monotonic()
for V,ids in order[:320]:
 z=subprocess.run(['/tmp/a373-union-mis-nt','1','100','1','1'],input=str(len(V))+' '+' '.join(map(str,V)),capture_output=True,text=True,timeout=5)
 a=z.stdout.strip();R.append(dict(ids=ids,pool=len(V),result=a))
 if a.startswith('ANSWER'):
  C=list(map(int,a.splitlines()[0].split()[1:]));assert len(set(C))==100 and all(d(x,y)>=3 for x,y in I.combinations(C,2))
  Path('/tmp/a373-near-triple-union-ANSWER.txt').write_text('\n'.join(''.join(map(str,W[w])) for w in C)+'\n');print('ACTUAL100 VERIFIED',ids,flush=True);break
 if len(R)%20==0:print('done',len(R),'caps',sum(r['result'].startswith('CAP') for r in R),'sec',round(time.monotonic()-start,2),flush=True)
 if time.monotonic()-start>80:break
Path(sys.argv[1]).write_text(json.dumps(dict(files=[p.name for p in F],eligible=len(Q),results=R)))
print('END',len(R),'of',len(Q),'cap',sum(r['result'].startswith('CAP') for r in R),flush=True)
