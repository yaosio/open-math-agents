from pathlib import Path
import json,subprocess,time,random
base=Path('/tmp/a373-two-center-localmaster-base.cnf');txt=base.read_text().splitlines();nv=int(txt[0].split()[2]);cl=txt[1:]
q=json.load(open('/tmp/a373-interface-materialized-cuts.json'))
f=Path('/tmp/a373-interface-materialized-master.cnf');f.write_text(f'p cnf {nv} {len(cl)+len(q)}\n'+'\n'.join(cl)+'\n'+'\n'.join(' '.join(str(-x) for x in a)+' 0' for a in q)+'\n')
data=[]
for name in ['localmaster','localmaster-more','incremental','phase','phase2','phase3']:
 data+=json.load(open('/tmp/a373-'+name+'-manifest.json'))
random.Random(20261229).shuffle(data)
data=data[:30];files=[str(f),'/tmp/a373-interface-gated.cnf','/tmp/a373-interface-binary.cnf'];result=[]
for ff in files:
 t=time.monotonic();p=subprocess.Popen(['/tmp/a373-incremental-phase',ff,'/tmp/a373-two-center-board.sign.cnf','/tmp/a373-incremental.slots'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY';startup=time.monotonic()-t
 times=[];statuses=[]
 for r in data:
  a=r['selected'];t=time.monotonic();p.stdin.write('MA 10 '+str(len(a))+' '+' '.join(map(str,a))+'\n');p.stdin.flush();rc=int(p.stdout.readline().split()[0]);times.append(time.monotonic()-t);statuses.append(rc)
 p.stdin.write('Q\n');p.stdin.flush();p.wait()
 print(ff,'startup',startup,'checks',sum(times),'total',startup+sum(times),'statuses',dict(__import__('collections').Counter(statuses)),flush=True);result.append(statuses)
assert all(r==result[0] for r in result) and all(x in (10,20) for x in result[0])
print('all',len(data),'exactly identical case outcomes',flush=True)
