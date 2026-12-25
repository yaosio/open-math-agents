"""Exact all-pivot guards, all endpoints, arbitrary pivot changes for each core."""
import concurrent.futures,subprocess,time,itertools,re,sys,os
from pathlib import Path
k,old,workers=map(int,sys.argv[1:4]);src=sys.argv[4:];root=Path('slice-scc-core-temp');root.mkdir(exist_ok=True)
cores=set();previous=set()
for file in src:
 A=tuple(sorted(tuple(map(int,l.split())) for l in Path(file).read_text().splitlines()))
 for i in range(k+1):
  for C in itertools.combinations(A,len(A)-i):
   cores.add(C)
   if i<=old:previous.add(C)
cores=sorted(cores-previous,key=lambda a:(-len(a),a));N=len(cores)
print('TOTAL distinct new cores',N,'deletions',old+1,'through',k,flush=True)
def run(j):
 if Path('answer-slice-scc.txt').exists():return j,'SKIP',0,0,0,0
 p=root/f'core-{j:06}.rules';p.write_text(''.join(f'{a} {b}\n'for a,b in cores[j]))
 z=subprocess.run(['timeout','90','./slice_scc_reach_minimal',str(p)],capture_output=True,text=True)
 if 'FOUND' in z.stdout:
  (root/'found.log').write_text(str(j)+'\n'+z.stdout);return j,'FOUND',0,0,0,0
 p.unlink()
 m=re.search(r'minimal masks (\d+) of (\d+)',z.stdout)
 t=re.search(r'evaluated minimal graphs (\d+) starts (\d+) max checked (\d+)',z.stdout)
 exact=z.returncode==0 and 'EXACT no51 for every pivot guard and all endpoints' in z.stdout and m and t
 return j,'EXACT' if exact else 'UNKNOWN',int(m[1])if m else 0,int(t[1])if t else 0,int(t[2])if t else 0,int(t[3])if t else 0
start=time.monotonic();done=0;graphs=0;starts=0
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j)for j in range(N)]):
  j,s,m,g,t,b=f.result()
  if s=='EXACT':done+=1;graphs+=g;starts+=t
  print(j,s,'minimal slices',m,'graphs',g,'starts',t,'checked max',b,'done',done,'total graphs',graphs,'total starts',starts,'wall',time.monotonic()-start,flush=True)
print('DONE',done,'of',N,'graphs',graphs,'starts',starts,'seconds',time.monotonic()-start,flush=True)
