"""Learn independently verified sign-algebra cores from repair patterns surviving atlas."""
import json,sys,subprocess,time,itertools,hashlib
from pathlib import Path
from two_center_linear_plus import proof,X
base=Path(sys.argv[2]);cad=sys.argv[3];trim=sys.argv[4]
seed=json.load(open(str(base)+'.seedgroups.json'))[0];B=set(seed['base'])
samples=json.load(open('/tmp/a373-atlas2-sample.json'));data=json.load(open(str(base)+'.slots'))
xvars=[x for j,x,sg in data['slots']]
txt=Path(str(base)+'.sign.cnf').read_text().splitlines();sn=int(txt[0].split()[2]);sc=txt[1:]
records=[]
def run(core,label,lim=8):
 fn=Path(str(base)+f'.sample-{label}.cnf');out=fn.with_suffix('.out');pr=fn.with_suffix('.drat');co=fn.with_suffix('.core');lo=fn.with_suffix('.verify')
 cl=sc+[f'{x} 0' for x in sorted(core)]
 fn.write_text(f'p cnf {sn} {len(cl)}\n'+'\n'.join(cl)+'\n')
 with out.open('w') as o:rc=subprocess.run([cad,'-q','-t',str(lim),str(fn),str(pr)],stdout=o).returncode
 if rc!=20:return rc,None
 with lo.open('w') as o:subprocess.run([trim,str(fn),str(pr),'-c',str(co)],stdout=o,stderr=subprocess.STDOUT)
 assert 's VERIFIED' in lo.read_text()
 unit={int(l.split()[0]) for l in co.read_text().splitlines()[1:] if len(l.split())==2}
 return rc,dict(core=sorted(set(core)&unit),cnf=hashlib.sha256(fn.read_bytes()).hexdigest(),proof=hashlib.sha256(pr.read_bytes()).hexdigest())
for i,e in enumerate(samples):
 sel=sorted(B-set(e['remove'])|set(e['add']));assert len(sel)==98
 t=time.monotonic();core,rows,rk=proof(sel)
 algebra=core is not None
 if algebra:
  # minimize only exact linear contradiction, then independently DRAT verify.
  again=True
  while again:
   again=False
   for x in list(core):
    q=[v for v in core if v!=x]
    c,_,_=proof(q)
    if c is not None:core=c;again=True;break
 else:core=sel
 rc,rec=run(core,str(i))
 if rc==10:
  print('positive sign candidate',i,flush=True);break
 if rc==20:
  rec.update(sample=i,algebra=algebra,selected=sel)
  records.append(rec)
  Path('/tmp/a373-sample-refutations.json').write_text(json.dumps(records,indent=2)+'\n')
  print(i,'algebra',algebra,'core',len(rec['core']),'seconds',round(time.monotonic()-t,3),flush=True)
 else: print(i,'UNKNOWN',round(time.monotonic()-t,3),flush=True)
