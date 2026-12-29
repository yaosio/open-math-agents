import subprocess,time,json
from pathlib import Path
cases=json.load(open('/tmp/a373-global-projected-benders-manifest.json'))
dummy=Path('/tmp/a373-projection2-dummy.cnf');dummy.write_text('p cnf 1 1\n1 0\n')
for name in ['global-projected-sign','global-projected-compact-sign']:
 t=time.monotonic();p=subprocess.Popen(['/tmp/a373-incremental-phase',str(dummy),'/tmp/a373-'+name+'.cnf','/tmp/a373-global-projected.slots'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY';start=time.monotonic()-t;times=[]
 for r in cases:
  q=[x+2 for x in r['selected']];t=time.monotonic();p.stdin.write('S 15 '+str(len(q))+' '+' '.join(map(str,q))+'\n');p.stdin.flush();s=p.stdout.readline().split();assert s[0]=='20';times.append(time.monotonic()-t)
 p.stdin.write('Q\n');p.stdin.flush();p.wait()
 print(name,'cases',len(cases),'startup',start,'solves',sum(times),'total',start+sum(times),'times',times,flush=True)
