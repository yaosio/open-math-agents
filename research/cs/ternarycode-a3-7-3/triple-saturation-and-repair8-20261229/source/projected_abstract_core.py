"""Generalize exact projected no-triple UNSAT cores to sparse abstract edge/hyperedge patterns.
No geometry assumed beyond retained d1/d2 edges and true 2-/3-axis affine triple constraints.
"""
from itertools import product,combinations,permutations
from pathlib import Path
from cnf_counter import CNF
import json,sys,subprocess,time
F=list(product(range(3),repeat=5))
def build(Q):
 C=CNF(0);Y=[[[C.var() for _ in range(3)] for c in (0,1)] for i in Q];gates={};W=[F[i] for i in Q];ix={w:i for i,w in enumerate(W)}
 for y in Y:
  for q in y:
   C.add(*q)
   for a,b in combinations(q,2):C.add(-a,-b)
 for i,j in combinations(range(len(Q)),2):
  d=sum(a!=b for a,b in zip(W[i],W[j]))
  if d not in (1,2):continue
  v=C.var();gates[v]=(d,i,j)
  if d==1:
   for c in range(2):
    for t in range(3):C.add(-v,-Y[i][c][t],-Y[j][c][t])
  else:
   for a,b in product(range(3),repeat=2):C.add(-v,-Y[i][0][a],-Y[j][0][a],-Y[i][1][b],-Y[j][1][b])
 H=set()
 for i,j in combinations(range(len(Q)),2):
  a,b=W[i],W[j];d=sum(x!=y for x,y in zip(a,b))
  if d not in (2,3):continue
  w=tuple(x if x==y else 3-x-y for x,y in zip(a,b));k=ix.get(w)
  if k is None:continue
  h=tuple(sorted((i,j,k)))
  if h in H:continue
  H.add(h);v=C.var();gates[v]=(d+2,*h)
  if d==2:
   for c in range(2):
    for a in range(3):
     for p in permutations(range(3)):C.add(-v,*[-Y[i][c][a] for i in h],*[-Y[i][1-c][t] for i,t in zip(h,p)])
  else:
   for a,b in product(range(3),repeat=2):C.add(-v,*[-Y[i][0][a] for i in h],*[-Y[i][1][b] for i in h])
 return C,gates
if __name__=='__main__':
 cad,trim=sys.argv[1:3];J=json.load(open('/tmp/a373-global-projected-four-A-notriple-global-benders-manifest.json'));out=[];start=time.monotonic()
 dummy=Path('/tmp/a373-projection2-dummy.cnf');sl=Path('/tmp/a373-projection2-dummy.slots');sl.write_text('1\n')
 for j,r in enumerate(J):
  if not r['global_core']:continue
  Q=r['core'];C,G=build(Q);f=Path(f'/tmp/a373-projected-abstract-core-{j}.cnf');C.dump(f);p=subprocess.Popen(['/tmp/a373-incremental-phase',str(dummy),str(f),str(sl)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
  def ask(q,lim):
   p.stdin.write('S '+str(lim)+' '+str(len(q))+' '+' '.join(map(str,q))+'\n');p.stdin.flush();rc,*r=map(int,p.stdout.readline().split());return rc,r
  rc,q=ask(list(G),5)
  if rc!=20:print(j,'abstract model did not refute',rc,flush=True);p.stdin.write('Q\n');p.stdin.flush();p.wait();continue
  t=time.monotonic()
  for x in list(q):
   if x not in q or time.monotonic()-t>2:continue
   rc,s=ask([v for v in q if v!=x],1)
   if rc==20:q=s
  p.stdin.write('Q\n');p.stdin.flush();p.wait()
  for v in q:C.add(v)
  f=C.dump(f) or f;pr=f.with_suffix('.drat');o=f.with_suffix('.out');v=f.with_suffix('.verify')
  with o.open('w') as a:rc=subprocess.run([cad,'-q','-t','5',str(f),str(pr)],stdout=a).returncode
  if rc!=20:print(j,'independent cap',rc,flush=True);continue
  with v.open('w') as a:subprocess.run([trim,str(f),str(pr)],stdout=a,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in v.read_text()
  H=[G[x] for x in q];nodes=sorted({i for h in H for i in h[1:]});m={i:k for k,i in enumerate(nodes)};H=[(h[0],*[m[i] for i in h[1:]]) for h in H]
  out.append(dict(core=j,original=Q,vertices=len(nodes),pattern=H,edges=len(G),retained=len(H),verified=True));print(j,'vertices',len(Q),'->',len(nodes),'constraints',len(G),'->',len(H),flush=True)
 print('total',len(out),'seconds',time.monotonic()-start);json.dump(out,open('/tmp/a373-projected-abstract-cores.json','w'))
