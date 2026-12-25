"""Exact bounded deletion pilot for acyclic order/terminal domains
after commutation thresholds. All caps UNKNOWN, no negative claim unless
all starts for all listed cases are exhausted.
"""
from pathlib import Path
from math import prod
from concurrent.futures import ThreadPoolExecutor,as_completed
import subprocess,time,random
R={}
for l in open('literal-acyclic-surviving-terms.txt'):
 a=list(map(int,l.split()));R[tuple(a[:14])]=set(a[15:])
def threshold(a,z):
 t=[0 if z>>j&1 else -1 for j in range(14)]
 for j in range(1,14):
  for k in range(j-1,-1,-1):
   p=list(range(14));p[j]=k
   for i in range(k,j):p[i]=i+1
   q=[0]*14;w=0
   for i in range(14):q[p[i]]=p[a[i]];w|=(z>>i&1)<<p[i]
   if w not in R.get(tuple(q),()):t[j]=max(t[j],k);break
 return t
def rowcount(a,j,t):
 def n(k):
  # canonical choices all guard positions <k
  seen=set();r=1
  for p in range(k):
   if p==a[j] or p==j or p in seen:continue
   seen.add(p)
   if a[p]<k and a[p]!=j:seen.add(a[p]);r*=3
   else:r*=2
  return r+int(a[j]<k)
 return n(j)-(n(t)if t>=0 else 0)
cases=[]
for a,T in R.items():
 for z in T:
  t=threshold(a,z);c=prod(rowcount(a,j,t[j])for j in range(14));cases.append((c,a,z,t))
cases.sort();print('smallest raw canonical counts',[(x[0],x[3])for x in cases[:6]],flush=True)
root=Path('dag-template-pilot');root.mkdir(exist_ok=True)
# Full all-start pilot for simplest terminal domain, plus 12 distributed
# cases (single start initially). Distinct order families not assumed disjoint.
jobs=[]
for i in [0,1,2,3,4,5,10,20,50,100,500,1000,5000,10000,15000,20000]:
 c,a,z,t=cases[i];mp=[None]*14;k=0
 for j in range(14):
  if j<a[j]:mp[j]=2*k;mp[a[j]]=2*k+1;k+=1
 goal=sum(1<<(mp[j]//2)for j in range(14)if z>>j&1 and mp[j]&1)
 starts=[s for s in range(128)if not s&1 and (s^goal).bit_count()%2]
 if i!=0:starts=[min(starts,key=lambda s:(s^goal).bit_count())]
 for s in starts:
  m=[x^(s>>(x//2)&1)for x in mp]
  tag=f'{i:05}-{s:03}';p=root/f'{tag}.rules';q=root/f'{tag}.req';g=root/f'{tag}.goal'
  p.write_text(''.join(f'{m[p]} {m[j]}\n'for j in range(14)for p in range(j)))
  q.write_text(''.join(f'{m[j]} {sum(1<<m[p]for p in range(t[j],j))}\n'for j in range(14)if t[j]>=0))
  g.write_text(f'{goal^s}\n')
  jobs.append((tag,c,goal^s,p,q,g))
def run(job):
 tag,c,goal,p,q,g=job;log=root/f'{tag}.log'
 with log.open('w')as o:r=subprocess.run(['timeout','45','./edge_delete_canonical_clause','7','51',str(p),str(goal),'300000','1','','',str(g),str(q)],stdout=o,stderr=subprocess.STDOUT)
 ls=log.read_text().splitlines();return tag,c,r.returncode,ls[-1]if ls else 'missing'
t=time.monotonic();done=0
with ThreadPoolExecutor(max_workers=8)as ex:
 for f in as_completed([ex.submit(run,j)for j in jobs]):
  z=f.result();done+=1;print(z,'done',done,'of',len(jobs),'wall',time.monotonic()-t,flush=True)
