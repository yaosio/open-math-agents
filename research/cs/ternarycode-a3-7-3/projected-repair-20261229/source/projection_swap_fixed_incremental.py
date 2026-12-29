"""One reusable solver, each capacity-surviving orbit fixed by positive occupancy assumptions."""
import json,time,sys,subprocess,itertools
from pathlib import Path
name=sys.argv[1];coords=sys.argv[2];lim=int(sys.argv[3]);N=int(sys.argv[4])
j=json.load(open(f'/tmp/a373-{name}-{coords}-swap-orbits.json'));P=set(j['P']);F=list(itertools.product(range(3),repeat=5))
cnf=Path(f'/tmp/a373-projection2-pruned-swap1-{name}-{coords}.cnf');assert cnf.exists()
dummy=Path('/tmp/a373-projection2-dummy.cnf');dummy.write_text('p cnf 1 1\n1 0\n')
p=subprocess.Popen(['/tmp/a373-incremental-phase',str(dummy),str(cnf),'/tmp/a373-incremental.slots'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
known=[];records=[];t0=time.monotonic();covered=0
for i,(d,x,y,mult) in enumerate(j['orbits'][:N]):
 sel={a+2 for a in P-{d}|{x,y}};assert len(sel)==100
 if any(q<=sel for q in known):rc=20;t=0;core=[];cert='prior-core'
 else:
  t=time.monotonic();p.stdin.write('S '+str(lim)+' '+str(len(sel))+' '+' '.join(map(str,sorted(sel)))+'\n');p.stdin.flush();rc,*core=map(int,p.stdout.readline().split());t=time.monotonic()-t;cert='sat-solver'
  if rc==20:assert set(core)<=sel and core;known.append(set(core))
 if rc==20:covered+=mult
 if rc==10:
  M=set(core);out=[]
  for k in sorted(a-2 for a in sel):
   y=[next(t for t in range(3) if 245+6*k+3*c+t in M) for c in range(2)]
   w=[0]*7
   for a,b in zip(j['coords'],y):w[a]=b
   for a,b in zip([a for a in range(7) if a not in j['coords']],F[k]):w[a]=b
   out.append(w)
  assert len(out)==100 and all(sum(a!=b for a,b in zip(u,v))>=3 for u,v in itertools.combinations(out,2))
  Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in out)+'\n');print('ANSWER',flush=True);break
 records.append(dict(i=i,d=d,x=x,y=y,mult=mult,status=rc,seconds=t,core=core,source=cert))
 print(i,rc,round(t,4),'core',len(core),'covered',covered,'of',sum(r[3] for r in j['orbits']),flush=True)
 json.dump(records,open(f'/tmp/a373-{name}-{coords}-fixed-swap-manifest.json','w'),indent=2)
p.stdin.write('Q\n');p.stdin.flush();p.wait()
print('total',len(records),covered,time.monotonic()-t0,flush=True)
