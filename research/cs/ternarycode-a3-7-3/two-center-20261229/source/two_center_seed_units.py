"""One category removed and two added, while every suffix sign may be reassigned."""
import json,sys,subprocess,time,itertools,hashlib
from pathlib import Path
from cnf_counter import CNF
base=Path(sys.argv[1]);cad=sys.argv[2];trim=sys.argv[3];limit=int(sys.argv[4])
j=json.load(open(str(base)+'.slots'));cats=j['cats'];slots=j['slots'];xs=[x for c,x,sg in slots]
txt=Path(str(base)+'.sign.cnf').read_text().splitlines();sn=int(txt[0].split()[2]);sc=txt[1:]
manifest=json.load(open(str(base)+'.seedgroups.json'))
from two_center_capacity_prune import prune
for rec in manifest[:3]:
 keep=rec['base'];assert len(keep)==97;other=sorted(set(xs)-set(keep))
 C=CNF(sn)
 C.exact([-x for x in keep],1);C.exact(other,2)
 remov,allowed,pair,pred=prune(keep);rm=(1<<len(remov))-1;O=set(other)
 pairs=[]
 for x,y in itertools.combinations(sorted(O),2):
  r=allowed[x]&allowed[y]&pair.get((x,y),rm)
  if pred.get(x) in O-{y} or pred.get(y) in O-{x}:r=0
  if r:pairs.append((x,y,r))
 # Use positive/negative units to eliminate inactive slots before pair constraints.
 active={a for x,y,r in pairs for a in (x,y)}
 union=0
 for x,y,r in pairs:union|=r
 for x in O-active:C.add(-x)
 for x in set(keep)-{r for i,r in enumerate(remov) if union>>i&1}:C.add(x)
 allowed_pairs={(x,y):r for x,y,r in pairs}
 for x,y in itertools.combinations(sorted(active),2):
  r=allowed_pairs.get((x,y),0)
  C.add(-x,-y,*[-u for i,u in enumerate(remov) if r>>i&1])
 print('active external slots',len(active),'candidate pairs',len(pairs),'candidate deletions',union.bit_count(),'variables',C.n,'clauses',len(C.C),flush=True)
 cl=sc+[" ".join(map(str,q))+" 0" for q in C.C]
 fn=Path(str(base)+f".seedunits-{rec['case']}.cnf");out=fn.with_suffix('.out');proof=fn.with_suffix('.drat');log=fn.with_suffix('.verify')
 fn.write_text(f'p cnf {C.n} {len(cl)}\n'+'\n'.join(cl)+'\n')
 t=time.monotonic()
 with out.open('w') as o:rc=subprocess.run([cad,'-q','-t',str(limit),str(fn),str(proof)],stdout=o).returncode
 dt=time.monotonic()-t
 if rc==10:
  ass={int(x) for l in out.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if x!='0'}
  W=[(0,)*7,(1,1,1,0,0,0,0)]
  for j,x,sg in slots:
   if x not in ass:continue
   p,u,*_=cats[j];w=list(p)+[0]*4
   for i,l in sg.items():w[int(i)+3]=2 if l in ass else 1
   W.append(tuple(w))
  assert len(set(W))==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in itertools.combinations(W,2))
  Path(str(base)+'.ANSWER').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('100-word witness independently checked!',flush=True);break
 if rc==20:
  with log.open('w') as o:subprocess.run([trim,str(fn),str(proof)],stdout=o,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in log.read_text()
 print(rec['case'],rec['name'],'VERIFIED' if rc==20 else 'UNKNOWN','seconds',round(dt,3),flush=True)
