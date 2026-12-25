import subprocess,random,sys,time,re
from pathlib import Path
base=sys.argv[1]; n=len(Path(base).read_text().splitlines());limit=int(sys.argv[2]);tries=int(sys.argv[3]);seed=int(sys.argv[4])
rng=random.Random(seed);known={};cores=set();start=time.monotonic()
def check(m):
 if m in known:return known[m]
 if any((c&m)==c for c in cores):return True
 try:
  r=subprocess.run(['./edge_delete_fixedcore',base,str(m),str(limit)],capture_output=True,text=True,timeout=30,check=True)
 except subprocess.TimeoutExpired:
  print('timeout',m,flush=True);known[m]=False;return False
 if 'FOUND' in r.stdout:
  print(r.stdout,flush=True);sys.exit(0)
 out=r.stdout.splitlines()[-1];print(out,flush=True)
 exact=' EXACT ' in out
 known[m]=exact
 return exact
for run in range(tries):
 m=(1<<n)-1;assert check(m)
 order=rng.sample(range(n),n)
 for i in order:
  z=m&~(1<<i)
  if check(z):m=z
 cores={c for c in cores if not (c&m)==m};cores.add(m)
 print('CORE',run,m,m.bit_count(),[i for i in range(n)if m>>i&1],'elapsed',time.monotonic()-start,flush=True)
Path(f'fixed-cores-{seed}.txt').write_text(''.join(f'{c}\n'for c in sorted(cores)))
