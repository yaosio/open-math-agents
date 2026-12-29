"""Broader repair: keep exact 2-trit prefix + 5-position support, reassign all nonzero signs."""
from itertools import product,combinations
from collections import defaultdict
from pathlib import Path
import numpy as np,json,sys,subprocess,time,tarfile,hashlib
from cnf_counter import CNF
cad,trim,archive=sys.argv[1:4];limit=int(sys.argv[4])
C=CNF(0);cats=[];D=defaultdict(list);slots=[];cap={0:1,1:1,2:1,3:2,4:2,5:4}
for p in product(range(3),repeat=2):
 for u in range(32):
  if sum(x!=0 for x in p)+u.bit_count()<3:continue
  i=len(cats);cats.append((p,u));ss=[]
  for j in range(cap[u.bit_count()]):
   x=C.var();sg={i:C.var() for i in range(5) if u>>i&1};slots.append((i,x,sg));D[i].append(x);ss.append((x,sg))
  for (x,a),(y,b) in zip(ss,ss[1:]):
   C.add(-y,x);e=y
   for k in a:
    C.add(-e,-a[k],b[k]);z=C.var();C.add(-z,e);C.add(-z,-a[k],b[k]);C.add(-z,a[k],-b[k]);C.add(-e,-a[k],-b[k],z);C.add(-e,a[k],b[k],z);e=z
   C.add(-e)
pairs=0
for (i,x,a),(j,y,b) in combinations(slots,2):
 p,u=cats[i];q,v=cats[j];d=sum(x!=y for x,y in zip(p,q))+(u^v).bit_count()
 if d>=3:continue
 need=3-d;co=list(set(a)&set(b))
 if len(co)<need:C.add(-x,-y);continue
 zz=[]
 for k in co:
  A,B=a[k],b[k];z=C.var();C.add(-A,-B,-z);C.add(A,B,-z);C.add(-A,B,z);C.add(A,-B,z);zz.append(z)
 for sub in combinations(zz,len(zz)-need+1):C.add(-x,-y,*sub)
 pairs+=1
fn0=Path('/tmp/a373-prefix2-sign.cnf');C.dump(fn0);json.dump(dict(cats=cats,slots=slots),open('/tmp/a373-prefix2-slots.json','w'))
print('prefix2 categories',len(cats),'slots',len(slots),'geometry',C.n,len(C.C),'pairs',pairs,flush=True)
txt=fn0.read_text().splitlines();n=int(txt[0].split()[2]);geom=txt[1:];xs={x for i,x,s in slots};lookup={(p,u):i for i,(p,u) in enumerate(cats)}
with tarfile.open(archive) as t:
 names=[x for x in t.getnames() if x.startswith('orbseed-') and x.endswith('.txt')]
 data=[(x,t.extractfile(x).read().decode()) for x in names]
records=[];case=0
for name,raw in data:
 W=np.array([list(map(int,l)) for l in raw.splitlines() if len(l)==7 and all(c in '012' for c in l)],dtype=int)
 assert len(W)==99 and min(np.count_nonzero(a!=b) for a,b in combinations(W,2))>=3
 DD=np.count_nonzero(W[:,None]!=W[None,:],axis=-1);deg=(DD==3).sum(axis=1)
 # Pick high-degree origin and two prefix choices with high residual sign ambiguity.
 a=int(np.argmax(deg));V=(W-W[a])%3
 choices=[]
 for p in combinations(range(7),2):
  r=[i for i in range(7) if i not in p];U=V[:,list(p)+r];cnt=defaultdict(int)
  for i,w in enumerate(U):
   if i==a:continue
   u=sum(1<<k for k,v in enumerate(w[2:]) if v!=0);cnt[lookup[tuple(w[:2]),u]]+=1
  # Favor fewer repeated categories and more free sign bits.
  score=sum((cats[i][1].bit_count()-1)*k for i,k in cnt.items())-2*sum(k-1 for k in cnt.values())
  choices.append((score,p,cnt))
 for score,p,cnt in sorted(choices,key=lambda q:q[0],reverse=True)[:2]:
  B={x for i,k in cnt.items() for x in D[i][:k]}
  assert len(B)==98
  # Category-preserving add-one, all 99 signs free. Presence thresholds preserve prefix slot order.
  options=[D[i][cnt.get(i,0)] for i in D if cnt.get(i,0)<len(D[i])]
  # Simple capacity screen: no fixed prefix group may exceed ternary length5 max18.
  freq=defaultdict(int)
  for i,k in cnt.items():freq[cats[i][0]]+=k
  freq[(0,0)]+=1
  options=[x for x in options if freq[cats[next(i for i,y in D.items() if x in y)][0]]<18]
  union=B|set(options);cl=geom+[f'{x} 0' for x in sorted(B)]+[f'{-x} 0' for x in sorted(xs-union)]
  cl+=[' '.join(map(str,options))+' 0']+[f'{-x} {-y} 0' for x,y in combinations(options,2)]
  fn=Path(f'/tmp/a373-prefix2-{case}.cnf');out=fn.with_suffix('.out');proof=fn.with_suffix('.drat');log=fn.with_suffix('.verify')
  fn.write_text(f'p cnf {n} {len(cl)}\n'+'\n'.join(cl)+'\n')
  t=time.monotonic()
  with out.open('w') as o:rc=subprocess.run([cad,'-q','-t',str(limit),str(fn),str(proof)],stdout=o).returncode
  dt=time.monotonic()-t
  if rc==10:
   ass={int(x) for l in out.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if x!='0'}
   V=[(0,)*7]
   for i,x,sg in slots:
    if x not in ass:continue
    p0,u=cats[i];q=list(p0)+[0]*5
    for j,l in sg.items():q[j+2]=2 if l in ass else 1
    V.append(tuple(q))
   assert len(set(V))==100 and min(sum(a!=b for a,b in zip(x,y)) for x,y in combinations(V,2))>=3
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in V)+'\n')
   print('FOUND 100 independently validated',name,p,flush=True);sys.exit(0)
  if rc==20:
   with log.open('w') as o:subprocess.run([trim,str(fn),str(proof)],stdout=o,stderr=subprocess.STDOUT)
   assert 's VERIFIED' in log.read_text()
   records.append(dict(case=case,name=name,origin=a,prefix=p,base=sorted(B),options=options,cnf=hashlib.sha256(fn.read_bytes()).hexdigest(),proof=hashlib.sha256(proof.read_bytes()).hexdigest()))
   Path('/tmp/a373-prefix2-manifest.json').write_text(json.dumps(records,indent=2))
  print(case,name,p,'options',len(options),'VERIFIED' if rc==20 else 'UNKNOWN','seconds',round(dt,3),flush=True)
  case+=1
