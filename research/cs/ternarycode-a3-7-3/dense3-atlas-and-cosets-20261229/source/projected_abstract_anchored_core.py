"""Extract DRAT-checked abstract patterns conditional on fixed projected anchors.
An anchor pin is a unary constraint, retained only if necessary. The matching
host must map that vertex to the corresponding fixed projected anchor."""
from projected_abstract_core import *
from cnf_counter import CNF
def buildp(Q,anchors):
 C,G=build(Q)
 # Y occupies the variables 2 through 1+6*len(Q), allocated in row-major order.
 for i,x in enumerate(Q):
  if x not in anchors:continue
  v=C.var();G[v]=(6,i,x)
  for c,t in enumerate(anchors[x]): C.add(-v,2+6*i+3*c+t)
 return C,G
if __name__=='__main__':
 cad,trim,kind=sys.argv[1:4]
 A=json.load(open(f'/tmp/a373-global-projected-five-{kind}-anchors.json'))
 anchors={x:w[:2] for x,w in zip(A['pids'],A['words'])}
 J=json.load(open(f'/tmp/a373-global-projected-five-{kind}-benders-manifest.json'))
 out=[];start=time.monotonic()
 dummy=Path('/tmp/a373-projection2-dummy.cnf');sl=Path('/tmp/a373-projection2-dummy.slots')
 for j,r in enumerate(J):
  if r['global_core']:continue
  Q=r['core'];C,G=buildp(Q,anchors);f=Path(f'/tmp/a373-projected-abstract-anchored-{kind}-{j}.cnf');C.dump(f)
  p=subprocess.Popen(['/tmp/a373-incremental-phase',str(dummy),str(f),str(sl)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
  def ask(q,lim):
   p.stdin.write('S '+str(lim)+' '+str(len(q))+' '+' '.join(map(str,q))+'\n');p.stdin.flush();rc,*r=map(int,p.stdout.readline().split());return rc,r
  rc,q=ask(list(G),5)
  if rc!=20:print(j,'abstract model not refuted',rc,flush=True);p.stdin.write('Q\n');p.stdin.flush();p.wait();continue
  t=time.monotonic()
  for x in list(q):
   if x not in q or time.monotonic()-t>3:continue
   rc,s=ask([v for v in q if v!=x],1)
   if rc==20:q=s
  p.stdin.write('Q\n');p.stdin.flush();p.wait()
  for v in q:C.add(v)
  C.dump(f);pr=f.with_suffix('.drat');o=f.with_suffix('.out');v=f.with_suffix('.verify')
  with o.open('w') as a:rc=subprocess.run([cad,'-q','-t','5',str(f),str(pr)],stdout=a).returncode
  if rc!=20:print(j,'independent cap',rc,flush=True);continue
  with v.open('w') as a:subprocess.run([trim,str(f),str(pr)],stdout=a,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in v.read_text()
  H=[G[x] for x in q];nodes=sorted({i for h in H for i in (h[1:2] if h[0]==6 else h[1:])});m={i:k for k,i in enumerate(nodes)}
  H=[(h[0],m[h[1]],h[2]) if h[0]==6 else (h[0],*[m[i] for i in h[1:]]) for h in H]
  out.append(dict(core=j,original=Q,vertices=len(nodes),pattern=H,edges=len(G),retained=len(H),verified=True));print(j,'vertices',len(Q),'->',len(nodes),'constraints',len(G),'->',len(H),'pins',sum(h[0]==6 for h in H),flush=True)
 print('total',len(out),'seconds',time.monotonic()-start);json.dump(out,open(f'/tmp/a373-projected-abstract-anchored-{kind}.json','w'))
