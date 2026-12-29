"""One category removed and two added; five suffix signs freely reassignable."""
import json,sys,itertools,time,subprocess,hashlib
from pathlib import Path
from collections import defaultdict
from cnf_counter import CNF
cad,trim=sys.argv[1:3];limit=int(sys.argv[3])
j=json.load(open('/tmp/a373-prefix2-slots.json'));cats=j['cats'];slots=j['slots'];D=defaultdict(list)
for k,x,sg in slots:D[k].append(x)
xs={x for k,x,sg in slots};pred={b:a for ss in D.values() for a,b in zip(ss,ss[1:])}
t=Path('/tmp/a373-prefix2-sign.cnf').read_text().splitlines();n=int(t[0].split()[2]);geom=t[1:]
atlas=[set(q) for q in json.load(open('/tmp/a373-prefix2-atlas-clauses.json'))]
records=[]
for rec in json.load(open('/tmp/a373-prefix2-manifest.json')):
 B=set(rec['base']);O=xs-B;C=CNF(n);C.exact([-x for x in sorted(B)],1);C.exact(sorted(O),2)
 R={max(y for y in ss if y in B) for ss in D.values() if any(y in B for y in ss)}
 allowed={x:set(R) for x in O};paired={}
 for a in atlas:
  out=a-B
  if not out:raise AssertionError('valid base violates atlas')
  if len(out)==1:allowed[next(iter(out))]&=a&B
  if len(out)==2:
   q=tuple(sorted(out));paired[q]=paired.get(q,set(R))&(a&B)
 for x in O:
  if pred.get(x) in B:allowed[x].discard(pred[x])
 P={}
 for x,y in itertools.combinations(sorted(O),2):
  r=allowed[x]&allowed[y]&paired.get((x,y),R)
  if pred.get(x) in O-{y} or pred.get(y) in O-{x}:r=set()
  if r:P[x,y]=r
 act={x for q in P for x in q};rem={x for r in P.values() for x in r}
 for x in O-act:C.add(-x)
 for x in B-rem:C.add(x)
 for x,y in itertools.combinations(sorted(act),2):
  r=P.get((x,y),set());C.add(-x,-y,*[-z for z in sorted(r)])
 print('case',rec['case'],'raw',len(R)*len(O)*(len(O)-1)//2,'atlas survives',sum(map(len,P.values())),'active outside',len(act),flush=True)
 cl=geom+[' '.join(map(str,q))+' 0' for q in C.C];fn=Path(f"/tmp/a373-prefix2-swap-{rec['case']}.cnf");out=fn.with_suffix('.out');proof=fn.with_suffix('.drat');log=fn.with_suffix('.verify')
 fn.write_text(f'p cnf {C.n} {len(cl)}\n'+'\n'.join(cl)+'\n');t=time.monotonic()
 with out.open('w') as o:rc=subprocess.run([cad,'-q','-t',str(limit),str(fn),str(proof)],stdout=o).returncode
 dt=time.monotonic()-t
 if rc==10:
  ass={int(x) for l in out.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if x!='0'}
  W=[(0,)*7]
  for i,x,sg in slots:
   if x not in ass:continue
   p,u=cats[i];w=list(p)+[0]*5
   for a,l in sg.items():w[int(a)+2]=2 if l in ass else 1
   W.append(tuple(w))
  assert len(set(W))==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in itertools.combinations(W,2))
  Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('100 words independently verified',flush=True);break
 if rc==20:
  with log.open('w') as o:subprocess.run([trim,str(fn),str(proof)],stdout=o,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in log.read_text();records.append(dict(case=rec['case'],cnf=hashlib.sha256(fn.read_bytes()).hexdigest(),proof=hashlib.sha256(proof.read_bytes()).hexdigest()))
  Path('/tmp/a373-prefix2-swap-manifest.json').write_text(json.dumps(records,indent=2))
 print(rec['case'],'VERIFIED' if rc==20 else 'UNKNOWN','seconds',round(dt,3),flush=True)
