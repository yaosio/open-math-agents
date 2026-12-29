"""One category removed and two added, while every suffix sign may be reassigned."""
import json,sys,subprocess,time,itertools,hashlib
from pathlib import Path
from cnf_counter import CNF
base=Path(sys.argv[1]);cad=sys.argv[2];trim=sys.argv[3];limit=int(sys.argv[4])
j=json.load(open(str(base)+'.slots'));cats=j['cats'];slots=j['slots'];xs=[x for c,x,sg in slots]
txt=Path(str(base)+'.sign.cnf').read_text().splitlines();sn=int(txt[0].split()[2]);sc=txt[1:]
manifest=json.load(open(str(base)+'.seedgroups.json'))
for rec in manifest[:1]:
 keep=rec['base'];assert len(keep)==97;other=sorted(set(xs)-set(keep))
 C=CNF(sn)
 C.exact([-x for x in keep],2);C.exact(other,3)
 p=json.load(open('/tmp/a373-prune2-atlas-unions.json'));R=p['rem'];sing={int(x):int(m,16) for x,m in p['single'].items()};pairs={tuple(map(int,k.split(','))):int(m,16) for k,m in p['pair'].items()};un=int(p['union'],16)
 for x in set(other)-sing.keys():C.add(-x)
 for x,y in itertools.combinations(sorted(sing),2):
  if (x,y) not in pairs:C.add(-x,-y)
 # Exactly two deleted slots already; selectors identify deletion pairs.
 select={}
 for i,(a,b) in enumerate(R):
  if un>>i&1:
   x=C.var();select[i]=x;C.add(-x,-a);C.add(-x,-b)
 C.add(*select.values())
 def impose(prefix,mask):
  good=mask&un;bad=un^good
  if good.bit_count()<=bad.bit_count():
   C.add(*prefix,*[x for i,x in select.items() if good>>i&1])
  else:
   for i,x in select.items():
    if bad>>i&1:C.add(*prefix,-x)
 for x,m in sing.items():impose([-x],m)
 for (x,y),m in pairs.items():
  if min(m.bit_count(),(un^m).bit_count())<=80:impose([-x,-y],m)
 atlas=json.load(open('/tmp/a373-local-atlas-clauses.json'));active=set(keep)|set(sing);B=set(keep);ncut=0
 for q in atlas:
  if set(q)<=active and len(set(q)-B)<=3:
   C.add(*[-x for x in q]);ncut+=1
 print('complete local atlas clauses',ncut,flush=True)
 print('domain-filtered 2-deletion model',C.n,'vars',len(C.C),'extra clauses',flush=True)
 cl=sc+[' '.join(map(str,q))+' 0' for q in C.C]
 fn=Path(str(base)+f".seedatlas2-{rec['case']}.cnf");out=fn.with_suffix('.out');proof=fn.with_suffix('.drat');log=fn.with_suffix('.verify')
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
