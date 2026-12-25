"""Bounded functional one-guard-per-effect topology portfolio. Exact
coverage of each completed chunk; twin symmetry may retain duplicates.
Count mode applies safe coarse and affine terminal-aware feedback bounds.
Solve mode tests survivors with all-start threshold center proof.
"""
import sys,subprocess,time,re,concurrent.futures
from pathlib import Path
mode=sys.argv[1];workers=int(sys.argv[2]);N=int(Path('functional-all-survivors-n14.txt').open().readline().split()[1])
jobs=[];a=0
while a<N:
 k=256 if a<25000 else 1024 if a<90000 else 2048
 b=min(N,a+k);jobs.append((a,b));a=b
def run(j):
 a,b=j;f=Path(f'functional-causal-survivor-{mode}-{a:06}-{b:06}.log')
 if f.exists()and(f.read_text().splitlines()or[''])[-1].startswith('DONE '):rc=0
 else:
  with f.open('w')as o:r=subprocess.run(['timeout','240','./functional_causal_hybrid','functional-all-survivors-n14.txt',str(a),str(b),'4'if mode=='count'else'6'],stdout=o,stderr=subprocess.STDOUT)
  rc=r.returncode
 l=f.read_text().splitlines();m=re.search(r'DONE matches (\d+) coarse (\d+) fine (\d+) evaluated (\d+) unanchored (\d+) certcalls (\d+) symbolicfirst (\d+) windowcuts \d+ observed (\d+) centers (\d+) skips (\d+)',l[-1])if l else None
 return a,b,rc,tuple(map(int,m.groups()))if m else (0,)*10
t=time.monotonic();done=matches=coarse=fine=evaluated=unanchored=cert=first=best=ce=sk=0
with concurrent.futures.ThreadPoolExecutor(max_workers=workers)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j)for j in jobs]):
  a,b,rc,(m,c,fine1,e,u,h,i,v,cc,s)=f.result()
  if rc==0 and Path(f'functional-causal-survivor-{mode}-{a:06}-{b:06}.log').read_text().splitlines()[-1].startswith('DONE'):
   done+=b-a;matches+=m;coarse+=c;fine+=fine1;evaluated+=e;unanchored+=u;cert+=h;first+=i;best=max(best,v);ce+=cc;sk+=s
  print(a,b,rc,m,c,fine1,e,'types',done,'matches',matches,'coarse',coarse,'fine',fine,'remaining',matches-coarse-fine,'evaluated',evaluated,'unanchored',unanchored,'cert',cert,'symbolicfirst',first,'observed',best,'centers',ce,'skips',sk,'wall',time.monotonic()-t,flush=True)
print('DONE types',done,'of',N,'matches',matches,'coarse',coarse,'fine',fine,'remaining',matches-coarse-fine,'evaluated',evaluated,'unanchored',unanchored,'cert',cert,'symbolicfirst',first,'observed',best,'centers',ce,'skips',sk,'wall',time.monotonic()-t,flush=True)
