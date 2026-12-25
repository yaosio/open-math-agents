import sys,subprocess,time,re,concurrent.futures
from pathlib import Path
mode=sys.argv[1];workers=int(sys.argv[2]);chunk=int(sys.argv[3]);begin=int(sys.argv[4])if len(sys.argv)>4 else 0
N=int(Path('functional-strong-n14.txt').open().readline().split()[1]);jobs=[(a,min(a+chunk,N))for a in range(begin,N,chunk)]
def run(j):
 a,b=j;f=Path(f'functional-strong-{mode}-{a:06}-{b:06}.log')
 if f.exists()and(f.read_text().splitlines()or[''])[-1].startswith('DONE '):rc=0
 else:
  with f.open('w')as o:r=subprocess.run(['timeout','180','./functional_strong_search','functional-strong-n14.txt',str(a),str(b),str(int(mode=='count'))],stdout=o,stderr=subprocess.STDOUT)
  rc=r.returncode
 l=f.read_text().splitlines();m=re.search(r'DONE static (\d+) strong (\d+) evaluated (\d+) observed best (\d+) centers (\d+) skips (\d+)',l[-1])if l else None
 return a,b,rc,tuple(map(int,m.groups()))if m else (0,)*6
t=time.monotonic();done=static=strong=ev=best=ce=sk=0
with concurrent.futures.ThreadPoolExecutor(max_workers=workers)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j)for j in jobs]):
  a,b,rc,(x,y,z,v,c,s)=f.result()
  if rc==0 and (x or y or z or Path(f'functional-strong-{mode}-{a:06}-{b:06}.log').read_text().splitlines()[-1].startswith('DONE')):done+=b-a;static+=x;strong+=y;ev+=z;best=max(best,v);ce+=c;sk+=s
  print(a,b,rc,x,y,z,'types',done,'static',static,'strong',strong,'evaluated',ev,'observed',best,'centers',ce,'skips',sk,'wall',time.monotonic()-t,flush=True)
print('DONE types',done,'of',N-begin,'static',static,'strong',strong,'evaluated',ev,'observed',best,'centers',ce,'skips',sk,'wall',time.monotonic()-t,flush=True)
