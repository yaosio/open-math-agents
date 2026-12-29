"""Single exact SAT test for all cumulative minimal exchanges lo..hi.
Shared cardinality thresholds reify deletion count, pair budget, and
candidate kernel thresholds; equal selected deletion/insertion counts."""
import json,time,subprocess,sys
from cnf_counter import CNF
from pathlib import Path
from itertools import combinations,product
F=list(product(range(3),repeat=7))
lo,hi,sec,idx=map(int,sys.argv[1:]);W=json.load(open('/tmp/a373-aligned-new-near100.json'))[idx]
bad=[(i,j) for i,j in combinations(range(100),2) if sum(a!=b for a,b in zip(F[W[i]],F[W[j]]))<3];assert len(bad)==1
endpoints=set(bad[0]);root=Path('../scratch-cache');ker=root/f'aligned-range-{idx}-{lo}-{hi}.kernel';f=root/f'aligned-range-{idx}-{lo}-{hi}.cnf';p=str(f)+'.drat'
t=time.monotonic()
with ker.open('w') as o:
 r=subprocess.run(['/tmp/a373-aligned-defect-range-kernel',str(lo),str(hi)],input=' '.join(map(str,W))+'\n',text=True,stdout=o,capture_output=False);assert r.returncode==0
sys.setrecursionlimit(15000)
with ker.open() as k:
 n=int(k.readline());C=CNF(0);X=[C.var() for _ in W];q=[];M=[];threshold=[]
 for _ in range(n):
  w,a,b,r=map(int,k.readline().split());q.append(w);M.append(a|(b<<64));threshold.append(r)
 Y=[C.var() for _ in q];D=[C.count(X,r) for r in range(hi+2)];E=[C.count(Y,r) for r in range(hi+2)]
 C.add(D[lo]);C.add(-D[hi+1]);C.add(-E[hi+1])
 for r in range(1,hi+1):C.add(-D[r],E[r]);C.add(D[r],-E[r])
 C.add(X[bad[0][0]],X[bad[0][1]])
 groups=[[] for _ in W]
 for i,m in enumerate(M):
  if threshold[i]>lo:C.add(-Y[i],D[threshold[i]])
  for j in range(100):
   if m>>j&1:C.add(-Y[i],X[j]);groups[j].append(Y[i])
 for j in range(100):
  if j not in endpoints:C.add(-X[j],C.count(groups[j],2))
 for l in k:
  i,j,r=map(int,l.split());C.add(-Y[i],-Y[j],D[r])
C.dump(f);print('build',idx,lo,hi,'n',C.n,'clauses',len(C.C),'prep',time.monotonic()-t,flush=True)
cad='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical';trim='/tmp/drat-trim/drat-trim'
r=subprocess.run([cad,'-t',str(sec),str(f),p],capture_output=True,text=True)
if r.returncode==10:
 z={int(x) for l in r.stdout.splitlines() if l.startswith('v ') for x in l[2:].split() if int(x)>0}
 Q=[w for i,w in enumerate(W) if X[i] not in z]+[w for i,w in enumerate(q) if Y[i] in z]
 assert len(Q)==len(set(Q))==100 and all(sum(a!=b for a,b in zip(F[i],F[j]))>=3 for i,j in combinations(Q,2))
 Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,F[w])) for w in Q)+'\n')
 print('ANSWER verified')
elif r.returncode==20:
 try:
  z=subprocess.run([trim,str(f),p],capture_output=True,text=True,timeout=120)
  print('UNSAT independently verified', 'VERIFIED' in z.stdout)
 except subprocess.TimeoutExpired:print('UNSAT checker timeout')
else:print('CAP no conclusion',r.returncode)
