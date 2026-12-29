"""Counterexample-driven exact local master: generalize every proof-backed sign core."""
import json,sys,subprocess,time,itertools,hashlib
from pathlib import Path
from local_core_library import possible,expand
base=Path('/tmp/a373-two-center-board');cad=sys.argv[2];trim=sys.argv[3];limit=int(sys.argv[4]);iterations=int(sys.argv[5])
j=json.load(open(str(base)+'.slots'));xs={x for k,x,sg in j['slots']}
mfn=Path('/tmp/a373-two-center-localmaster-base.cnf');txt=mfn.read_text().splitlines();mn=int(txt[0].split()[2]);mc=txt[1:]
sfn=Path(str(base)+'.sign.cnf');txt=sfn.read_text().splitlines();sn=int(txt[0].split()[2]);sc=txt[1:]
known=set(map(tuple,json.load(open('/tmp/a373-local-atlas6-clauses.json'))));cuts=[];manifest=[]
def write(fn,n,cl):fn.write_text(f'p cnf {n} {len(cl)}\n'+'\n'.join(cl)+'\n')
def vals(out):return {int(x) for l in out.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if x!='0'}
def learn(core):
 # Literal sign feasibility is independent of anchors and verifies the small core directly.
 if possible(core) is not False:return 0,core
 while True:
  found=False
  for x in core:
   q=[v for v in core if v!=x]
   if possible(q) is False:core=q;found=True;break
  if not found:break
 Q=expand(core);new=Q-known;known.update(new)
 cuts.extend([' '.join(str(-x) for x in q)+' 0' for q in sorted(new)])
 return len(new),core
initial=Path('/tmp/a373-localmaster-first.core')
if initial.exists():
 unit={int(l.split()[0]) for l in initial.read_text().splitlines()[1:] if len(l.split())==2};sel=set(json.load(open('/tmp/a373-localmaster-first-selected.json')))
 n,core=learn(sorted(sel&unit));print('initial literal core',len(core),'generalized',n,flush=True)
prev=Path('/tmp/a373-localmaster-manifest.json')
if prev.exists():
 for rec in json.load(open(prev)):
  n,core=learn(rec['minimized'])
  if not n and tuple(rec['core']) not in known:
   q=tuple(rec['core']);known.add(q);cuts.append(' '.join(str(-x) for x in q)+' 0')
 print('restored generalized cuts',len(cuts),flush=True)
for it in range(iterations):
 t=time.monotonic();fn=Path(f'/tmp/a373-localmaster-more-{it}.cnf');pr=fn.with_suffix('.drat');out=fn.with_suffix('.out')
 write(fn,mn,mc+cuts)
 with out.open('w') as o:rc=subprocess.run([cad,'-q','-t',str(limit),str(fn),str(pr)],stdout=o).returncode
 mt=time.monotonic()-t
 if rc!=10:print('master',rc,round(mt,3),'iteration',it,flush=True);break
 sel=sorted(xs&vals(out));assert len(sel)==98
 sf=fn.with_suffix('.sign.cnf');so=sf.with_suffix('.out');sp=sf.with_suffix('.drat');sl=sf.with_suffix('.verify');co=sf.with_suffix('.core')
 write(sf,sn,sc+[f'{x} 0' for x in sel]+[f'{-x} 0' for x in xs if x not in sel])
 t=time.monotonic()
 with so.open('w') as o:rc=subprocess.run([cad,'-q','-t',str(limit),str(sf),str(sp)],stdout=o).returncode
 st=time.monotonic()-t
 if rc==10:
  ass=vals(so);W=[(0,)*7,(1,1,1,0,0,0,0)]
  for k,x,sg in j['slots']:
   if x not in sel:continue
   p,u,*_=j['cats'][k];w=list(p)+[0]*4
   for i,a in sg.items():w[int(i)+3]=2 if a in ass else 1
   W.append(tuple(w))
  assert len(set(W))==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in itertools.combinations(W,2))
  Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('100 code verified!',flush=True);break
 if rc!=20:print('sign unknown',it,st,flush=True);break
 with sl.open('w') as o:subprocess.run([trim,str(sf),str(sp),'-c',str(co)],stdout=o,stderr=subprocess.STDOUT)
 assert 's VERIFIED' in sl.read_text();unit={int(l.split()[0]) for l in co.read_text().splitlines()[1:] if len(l.split())==2};core=sorted(set(sel)&unit);assert core
 t=time.monotonic();n,small=learn(core)
 if not n:
  # original sign proof and prefix heredity give an anchored exact no-good.
  # If literal feasibility unknown, do not generalize; the core alone is safe.
  q=tuple(core);assert q not in known;known.add(q);cuts.append(' '.join(str(-x) for x in q)+' 0');n=1
 manifest.append(dict(iteration=it,selected=sel,core=core,minimized=small,cnf=hashlib.sha256(sf.read_bytes()).hexdigest(),proof=hashlib.sha256(sp.read_bytes()).hexdigest()))
 Path('/tmp/a373-localmaster-more-manifest.json').write_text(json.dumps(manifest,indent=2))
 print(it,'master',round(mt,3),'sign',round(st,3),'core',len(core),'literal',len(small),'generalized',n,'total',len(cuts),'learn seconds',round(time.monotonic()-t,3),flush=True)
