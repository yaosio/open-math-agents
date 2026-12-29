"""Broadest category-preserving repair: keep only the 7-coordinate support multiset."""
import tarfile,json,sys,subprocess,time,itertools,hashlib
from pathlib import Path
from collections import Counter,defaultdict
import numpy as np
from cnf_counter import CNF
base=Path('/tmp/a373-unrestricted-board-3');cad,trim,archive=sys.argv[1:4];lim=int(sys.argv[4])
sl=json.load(open(str(base)+'.slots'));D=defaultdict(list);xs=set()
for s,x,sg in sl:D[s].append(x);xs.add(x)
txt=Path(str(base)+'.sign.cnf').read_text().splitlines();n=int(txt[0].split()[2]);geom=txt[1:]
with tarfile.open(archive) as t:
 names=[x for x in t.getnames() if x.startswith('orbseed-') and x.endswith('.txt')]
 data=[(x,t.extractfile(x).read().decode()) for x in names]
seen=set();records=[]
for name,raw in data:
 W=np.array([list(map(int,l)) for l in raw.splitlines() if len(l)==7 and all(c in '012' for c in l)],dtype=int)
 assert len(W)==99 and min(np.count_nonzero(a!=b) for a,b in itertools.combinations(W,2))>=3
 DD=np.count_nonzero(W[:,None]!=W[None,:],axis=-1);deg=(DD==3).sum(axis=1)
 pairs=sorted([(int(deg[i]+deg[j]),i,j) for i,j in zip(*np.where(DD==3)) if deg[i]>=deg[j] and deg[i]>=14],reverse=True)
 for _,a,b in pairs[:2]:
  p=np.r_[np.flatnonzero(W[a]!=W[b]),np.flatnonzero(W[a]==W[b])];V=((W-W[a])*np.where((W[b]-W[a])%3==2,2,1))%3;V=V[:,p]
  assert list(V[b])==[1,1,1,0,0,0,0]
  counts=Counter(sum(1<<i for i,x in enumerate(w) if x!=0) for j,w in enumerate(V) if j!=a)
  B={x for s,k in counts.items() for x in D[s][:k]};assert len(B)==98
  key=tuple(sorted(B))
  if key in seen:continue
  seen.add(key);options=[q[counts[s]] for s,q in D.items() if counts[s]<len(q)];union=B|set(options)
  cl=geom+[f'{x} 0' for x in sorted(B)]+[f'{-x} 0' for x in sorted(xs-union)]
  cl+=[' '.join(map(str,options))+' 0']+[f'{-x} {-y} 0' for x,y in itertools.combinations(options,2)]
  z=len(seen)-1;fn=Path(f'/tmp/a373-support-seed-{z}.cnf');out=fn.with_suffix('.out');pr=fn.with_suffix('.drat');log=fn.with_suffix('.verify')
  fn.write_text(f'p cnf {n} {len(cl)}\n'+'\n'.join(cl)+'\n');t=time.monotonic()
  with out.open('w') as o:rc=subprocess.run([cad,'-q','-t',str(lim),str(fn),str(pr)],stdout=o).returncode
  dt=time.monotonic()-t
  if rc==10:
   ass={int(x) for l in out.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if x!='0'}
   V=[(0,)*7]
   for s,x,sg in sl:
    if x not in ass:continue
    w=[0]*7
    for i,v in sg.items():w[int(i)]=2 if v in ass else 1
    V.append(tuple(w))
   assert len(set(V))==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in itertools.combinations(V,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in V)+'\n');print('100 independently verified',name,flush=True);sys.exit(0)
  if rc==20:
   with log.open('w') as o:subprocess.run([trim,str(fn),str(pr)],stdout=o,stderr=subprocess.STDOUT)
   assert 's VERIFIED' in log.read_text();records.append(dict(case=z,name=name,anchors=[int(a),int(b)],base=sorted(B),options=options,cnf=hashlib.sha256(fn.read_bytes()).hexdigest(),proof=hashlib.sha256(pr.read_bytes()).hexdigest()))
   Path('/tmp/a373-support-seed-manifest.json').write_text(json.dumps(records,indent=2))
  print(z,name,'options',len(options),'VERIFIED' if rc==20 else 'UNKNOWN','seconds',round(dt,3),flush=True)
