"""Identical-instance cold/incremental benchmark. Master inputs at each stage have the same clause set."""
import json,sys,subprocess,time,statistics
from pathlib import Path
driver,cad=sys.argv[1:3];base=Path('/tmp/a373-two-center-board')
S=Path(str(base)+'.sign.cnf');M=Path('/tmp/a373-two-center-localmaster-base.cnf');slots=json.load(open(str(base)+'.slots'))['slots'];xs={x for j,x,sg in slots}
manifest=json.load(open('/tmp/a373-incremental-manifest.json'));cuts=json.load(open('/tmp/a373-incremental-cuts.json'))
initial=len(cuts)-sum(r['new'] for r in manifest);assert initial==168192
lines=[' '.join(str(-x) for x in q)+' 0' for q in cuts]
txt=M.read_text().splitlines();mn=int(txt[0].split()[2]);mc=txt[1:]
txt=S.read_text().splitlines();sn=int(txt[0].split()[2]);sc=txt[1:]
def write(fn,n,c):Path(fn).write_text(f'p cnf {n} {len(c)}\n'+'\n'.join(c)+'\n')
def cold(fn):
 t=time.perf_counter();r=subprocess.run([cad,'-q','-t','30',fn],stdout=subprocess.DEVNULL);return r.returncode,time.perf_counter()-t
p=subprocess.Popen([driver,str(M),str(S),'/tmp/a373-incremental.slots'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True,bufsize=1)
t=time.perf_counter();assert p.stdout.readline().strip()=='READY';startup=time.perf_counter()-t
def add(batch):
 if not batch:return 0
 t=time.perf_counter();p.stdin.write(f'ADD {len(batch)}\n'+'\n'.join(batch)+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK';return time.perf_counter()-t
def cmd(s):
 t=time.perf_counter();p.stdin.write(s+'\n');p.stdin.flush();ret=p.stdout.readline();return list(map(int,ret.split())),time.perf_counter()-t
at=0;cm=[];im=[];cs=[];iss=[]
for i,r in enumerate(manifest[:10]):
 # At this stage both solvers see precisely the base plus the same learned prefix.
 upto=initial+sum(q['new'] for q in manifest[:i])
 ad=add(lines[at:upto]);at=upto
 ret,dt=cmd('M 30');assert ret[0]==10 and len(ret[1:])==98
 fn='/tmp/a373-bench-master.cnf';write(fn,mn,mc+lines[:upto]);rc,ct=cold(fn);assert rc==10
 cm.append(ct);im.append(ad+dt)
 sel=set(r['selected']);ass=sorted(sel)+[-x for x in sorted(xs-sel)]
 ret,dt=cmd('S 30 '+str(len(ass))+' '+' '.join(map(str,ass)));assert ret[0]==20
 fn='/tmp/a373-bench-sign.cnf';write(fn,sn,sc+[f'{x} 0' for x in ass]);rc,ct=cold(fn);assert rc==20
 cs.append(ct);iss.append(dt)
 print(i,'master clauses',len(mc)+upto,'cold',round(cm[-1],4),'incremental_add_and_solve',round(im[-1],4),'sign cold',round(cs[-1],4),'incremental',round(iss[-1],4),flush=True)
print('startup',round(startup,3),'master cold sum',round(sum(cm),3),'inc sum incl add',round(sum(im),3),'sign cold sum',round(sum(cs),3),'inc sum',round(sum(iss),3),flush=True)
print('medians',statistics.median(cm),statistics.median(im),statistics.median(cs),statistics.median(iss),flush=True)
p.stdin.write('Q\n');p.stdin.flush();p.wait(timeout=5)
