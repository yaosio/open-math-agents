"""One category removed and two added, while every suffix sign may be reassigned."""
import json,sys,subprocess,time,itertools,hashlib
from pathlib import Path
from cnf_counter import CNF
base=Path(sys.argv[1]);cad=sys.argv[2];trim=sys.argv[3];limit=int(sys.argv[4])
j=json.load(open(str(base)+'.slots'));cats=j['cats'];slots=j['slots'];xs=[x for c,x,sg in slots]
txt=Path(str(base)+'.sign.cnf').read_text().splitlines();sn=int(txt[0].split()[2]);sc=txt[1:]
manifest=json.load(open(str(base)+'.seedgroups.json'))
for rec in manifest[:3]:
 keep=rec['base'];assert len(keep)==97;other=sorted(set(xs)-set(keep))
 C=CNF(sn)
 C.exact([-x for x in keep],2);C.exact(other,3)
 # Include only parity clauses relevant when three external additions at most.
 cyc=json.load(open("/tmp/a373-two-center-xor.json"))
 B=set(keep)
 for q in cyc["triangles"]+cyc["five_cycles"]:
  if len(set(q)-B)<=3:C.add(*[-x for x in q])
 cl=sc+[' '.join(map(str,q))+' 0' for q in C.C]
 fn=Path(str(base)+f".seedswap2-{rec['case']}.cnf");out=fn.with_suffix('.out');proof=fn.with_suffix('.drat');log=fn.with_suffix('.verify')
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
