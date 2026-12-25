"""Iterate sound commuting-order refinement of actual endpoint triples.
Input exactly unresolved from prior exhaustive/limited pass. Each next
round assumes only earlier certified exclusions. Stops at fixed point.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
import subprocess,sys,re,time
prior=sys.argv[1];first=int(sys.argv[2]);cap=int(sys.argv[3]);maximum=int(sys.argv[4])
for rnd in range(first,first+maximum):
 N=sum(1 for _ in open(prior));k=(N+7)//8
 if N==0:break
 t=time.monotonic();jobs=[]
 for i in range(8):
  a=i*k;b=min(N,a+k)
  if a<b:jobs.append((i,a,b))
 def run(z):
  i,a,b=z;log=Path(f'dag-commute-r{rnd}-c{cap}-{i}.log');out=Path(f'dag-commute-r{rnd}-c{cap}-{i}-unresolved.txt')
  with log.open('w')as o:r=subprocess.run([sys.argv[5] if len(sys.argv)>5 else './dag_template_commutation_fixedpoint','literal-acyclic-surviving-terms.txt',prior,str(a),str(b),str(cap),str(out)],stdout=o,stderr=subprocess.STDOUT)
  x=log.read_text();m=re.search(r'DONE (\d+) (\d+) pairs (\d+) exact (\d+) unknown (\d+) nodes (\d+)',x)
  if not m:raise RuntimeError((i,r.returncode,x[-200:]))
  return i,tuple(map(int,m.groups())),out
 result=[]
 with ThreadPoolExecutor(max_workers=8)as ex:
  for f in as_completed([ex.submit(run,z)for z in jobs]):result.append(f.result())
 end=0;T=[0]*4;dest=f'dag-commute-r{rnd}-c{cap}-unresolved.txt'
 with open(dest,'w')as o:
  for i,(a,b,p,x,u,n),out in sorted(result):
   assert a==end and p==x+u;end=b;T=[v+w for v,w in zip(T,[p,x,u,n])];o.write(out.read_text())
 assert end==N==T[0]
 print('ROUND',rnd,'cap',cap,'input',N,'additional exact',T[1],'unresolved',T[2],'nodes',T[3],'wall',time.monotonic()-t,'output',dest,flush=True)
 prior=dest
 if T[2]==0 or T[1]==0:break
print('LAST',prior,flush=True)
