"""Resume exact 2-swap connected component exploration. Single-swap BFS
is fully exhausted at every stage. Only double-swap neighbors of newly
discovered classes need processing; earlier ranks were exhaustive.
"""
import sys,subprocess,struct,re,json
from pathlib import Path
p=Path(sys.argv[1]);start=int(sys.argv[2]);maxround=int(sys.argv[3]);out=[]
def meta(p):
 with p.open('rb') as f:return struct.unpack('<III',f.read(12))
for j in range(maxround):
 n,done,b=meta(p);assert n==done and start<=n
 q=p.with_name(p.stem+'-next.chk')
 r=subprocess.run(['/tmp/a373-global-valid99-double-swap-frontier-layered',str(p),str(q),'8000','120',str(start)],capture_output=True,text=True);assert r.returncode==0,r.stderr;print('ROUND',j,'base',n,'start',start,r.stdout.strip(),flush=True)
 k,d,_=meta(q);assert d==n
 out.append(dict(round=j,start=start,initial=n,frontier=k,frontier_log=r.stdout.strip()))
 if not r.stdout.strip().splitlines()[-1].startswith('ALL DOUBLE SWAPS ENUMERATED'):
  print('FRONTIER CAP; no closure',flush=True);break
 if k==n:print('DOUBLE COMPONENTS EXHAUSTED',n,flush=True);break
 z=subprocess.run(['/tmp/a373-global-valid99-switch-graph-layered','40000','120','/tmp/a373-valid99-switch-double-sample.txt',str(q)],capture_output=True,text=True);assert z.returncode==0,z.stderr;print(z.stdout.strip(),flush=True)
 if 'ACTUAL100 VERIFIED' in z.stdout:break
 h,done,_=meta(q);out[-1]['new_closed']=h;out[-1]['bfs_log']=z.stdout.strip()
 if h!=done:print('BFS CAP; no closure',flush=True);break
 p0=p.with_name(p.stem+'-prior.chk');p.replace(p0);q.replace(p)
 start=n
 Path(sys.argv[4]).write_text(json.dumps(out))
Path(sys.argv[4]).write_text(json.dumps(out))
