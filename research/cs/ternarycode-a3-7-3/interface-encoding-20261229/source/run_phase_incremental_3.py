"""Reuse incremental master/sign solver state and independently validate lifted cores."""
import json,sys,subprocess,time,hashlib,itertools
from pathlib import Path
from local_core_library import possible,expand
base=Path('/tmp/a373-two-center-board');driver=sys.argv[2];cad=sys.argv[3];trim=sys.argv[4];limit=int(sys.argv[5]);iterations=int(sys.argv[6])
j=json.load(open(str(base)+'.slots'));xs={x for k,x,sg in j['slots']}
slotsfile=Path('/tmp/a373-incremental.slots');slotsfile.write_text(' '.join(map(str,sorted(xs)))+'\n')
master='/tmp/a373-two-center-localmaster-base.cnf';sign=str(base)+'.sign.cnf';txt=Path(sign).read_text().splitlines();sn=int(txt[0].split()[2]);sc=txt[1:]
known=set(map(tuple,json.load(open('/tmp/a373-local-atlas6-clauses.json'))))
cuts=[];records=[]
def expand_core(q):
 if possible(q) is not False:return set(),q
 while True:
  yes=False
  for x in q:
   r=[v for v in q if v!=x]
   if possible(r) is False:q=r;yes=True;break
  if not yes:break
 new=expand(q)-known;known.update(new);return new,q
from incremental_minimize import minimize
from audit_occupancy_core_closure import close
for q in json.load(open(sys.argv[7] if len(sys.argv)>7 else '/tmp/a373-incremental-cuts.json')):
 q=tuple(q)
 if q not in known:known.add(q);cuts.append(q)
seeds=json.load(open('/tmp/a373-two-center-more-board.seedgroups.json'))
print('restored',len(cuts),'generalized learned clauses',flush=True)
err=open('/tmp/a373-phase-driver.err','w');p=subprocess.Popen([driver,master,sign,str(slotsfile)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=err,text=True,bufsize=1)
assert p.stdout.readline().strip()=='READY'
def add(c):
 if not c:return
 p.stdin.write('ADD '+str(len(c))+'\n'+'\n'.join(' '.join(str(-v) for v in q)+' 0' for q in c)+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
def cmd(s):
 p.stdin.write(s+'\n');p.stdin.flush();r=p.stdout.readline();assert r,r
 return list(map(int,r.split()))
add(cuts)
for i in range(iterations):
 if i%5==0:
  B=set(seeds[(i//5)%len(seeds)]['base'])
  p.stdin.write('P M '+str(len(xs))+' '+' '.join(str(x if x in B else -x) for x in sorted(xs))+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
 t=time.monotonic();ret=cmd(f'M {limit}');mt=time.monotonic()-t
 rc,*sel=ret
 if rc!=10:print('master',rc,round(mt,3),'case',i,flush=True);break
 assert len(sel)==98;sel=set(sel)
 ass=sorted(sel)+[-x for x in sorted(xs-sel)]
 t=time.monotonic();r=cmd(f'S {limit} {len(ass)} '+' '.join(map(str,ass)));st=time.monotonic()-t
 rc,*core=r
 if rc==10:
  vals=set(core);W=[(0,)*7,(1,1,1,0,0,0,0)]
  for k,x,sg in j['slots']:
   if x not in sel:continue
   p0,u,*_=j['cats'][k];w=list(p0)+[0]*4
   for l,a in sg.items():w[int(l)+3]=2 if a in vals else 1
   W.append(tuple(w))
  assert len(set(W))==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in itertools.combinations(W,2))
  Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('100 code independently checked!',flush=True);break
 if rc!=20:print('sign unknown',i,st,flush=True);break
 assert core and set(core)<=sel
 t=time.monotonic()
 # Positive-only incremental replay strips failed assumptions. Limit minimization queries/time.
 small=sorted(core);nq=0;t0=time.monotonic()
 def check(q):
  global nq
  nq+=1;rc,*failed=cmd('S 3 '+str(len(q))+' '+' '.join(map(str,q)))
  if rc==20:assert failed and set(failed)<=set(q);return sorted(set(failed))
  return None
 z=check(small)
 if z is not None:small=z
 step=max(1,len(small)//2)
 while step>=1 and nq<25 and time.monotonic()-t0<1.5:
  off=0
  while off<len(small) and nq<25 and time.monotonic()-t0<1.5:
   q=small[:off]+small[off+step:]
   if not q:off+=step;continue
   z=check(q)
   if z is not None:small=z;off=0;step=min(step,max(1,len(small)//2))
   else:off+=step
  if step==1:break
  step=max(1,step//2)
 cert='literal'
 if len(small)>12 or possible(small) is not False:
  fn=Path(f'/tmp/a373-phase3-core-{i}.cnf');out=fn.with_suffix('.out');pr=fn.with_suffix('.drat');log=fn.with_suffix('.verify')
  cl=sc+[f'{x} 0' for x in small];fn.write_text(f'p cnf {sn} {len(cl)}\n'+'\n'.join(cl)+'\n')
  with out.open('w') as o:rc=subprocess.run([cad,'-q','-t',str(limit),str(fn),str(pr)],stdout=o).returncode
  if rc!=20:
   if possible(small) is not False:print('independent core replay capped',i,flush=True);break
  else:
   with log.open('w') as o:subprocess.run([trim,str(fn),str(pr)],stdout=o,stderr=subprocess.STDOUT)
   assert 's VERIFIED' in log.read_text();cert='DRAT'
 lift=small if possible(small) is False else close(small)
 # Positive DRAT refutation plus predecessor closure implies literal infeasibility:
 # any fitting words can be sorted within their category. Independent CSP replay when cheap.
 if possible(lift) is True:raise AssertionError('invalid closed core')
 new=expand(lift)-known;known.update(new)
 if not new:
  q=tuple(small);assert q not in known;known.add(q);new={q}
 add(sorted(new));cuts.extend(sorted(new))
 records.append(dict(iteration=i,selected=sorted(sel),core=sorted(core),minimized=small,lifted=lift,cert=cert,new=len(new)))
 Path('/tmp/a373-phase3-manifest.json').write_text(json.dumps(records,indent=2))
 print(i,'master',round(mt,4),'sign',round(st,4),'core',len(core),'minimized',len(small),'overlap',len(sel&B),'queries',nq,'cert',cert,'new',len(new),'total',len(cuts),'learn',round(time.monotonic()-t,3),flush=True)
Path('/tmp/a373-phase3-cuts.json').write_text(json.dumps(cuts))
p.stdin.write('Q\n');p.stdin.flush();p.wait(timeout=5);err.close()
