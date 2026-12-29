import json,subprocess,sys,time,hashlib
from pathlib import Path
from incremental_minimize import minimize
driver,cad,trim=sys.argv[1:4]
base=Path('/tmp/a373-two-center-board');sign=str(base)+'.sign.cnf'
p=subprocess.Popen([driver,'/tmp/a373-inc-test.cnf',sign,'/tmp/a373-incremental.slots'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1,stderr=subprocess.DEVNULL)
assert p.stdout.readline().strip()=='READY'
def cmd(s):
 p.stdin.write(s+'\n');p.stdin.flush();return list(map(int,p.stdout.readline().split()))
txt=Path(sign).read_text().splitlines();n=int(txt[0].split()[2]);cl=txt[1:]
for r in json.load(open('/tmp/a373-seeded-incremental-manifest.json')):
 q,nq,elapsed=minimize(r['core'],cmd,3)
 f=Path(f"/tmp/a373-minbench-{r['iteration']}.cnf");out=f.with_suffix('.out');pr=f.with_suffix('.drat');log=f.with_suffix('.verify')
 f.write_text(f'p cnf {n} {len(cl)+len(q)}\n'+'\n'.join(cl+[f'{x} 0' for x in q])+'\n')
 t=time.monotonic()
 with out.open('w') as o:rc=subprocess.run([cad,'-q','-t','10',str(f),str(pr)],stdout=o).returncode
 if rc==20:
  with log.open('w') as o:subprocess.run([trim,str(f),str(pr)],stdout=o,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in log.read_text()
 print(r['iteration'],'original',len(r['core']),'literal',len(r['minimized']),'incremental',len(q),'queries',nq,'min seconds',round(elapsed,3),'verify',rc,round(time.monotonic()-t,3),flush=True)
p.stdin.write('Q\n');p.stdin.flush();p.wait(timeout=5)
