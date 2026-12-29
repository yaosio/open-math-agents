"""Identical 99/98-fixed direct cases across unary and binary cardinality encodings."""
from direct_ternary_packing import *
a=(0,)*7;b=(1,1,1,0,0,0,0);V=[w for w in F if w in [a,b] or min(sum(i!=j for i,j in zip(w,v)) for v in [a,b])>=3];X={w:i+2 for i,w in enumerate(V)}
cases=[]
with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
 for name in ['orbseed-1.txt','orbseed-2.txt','orbseed-3.txt']:
  W=np.array([list(map(int,l)) for l in tar.extractfile(name).read().decode().splitlines() if len(l)==7]);D=np.count_nonzero(W[:,None]!=W[None,:],axis=2);deg=(D==3).sum(axis=1);i=int(deg.argmax());j=int(np.flatnonzero(D[i]==3)[0])
  R=(W-W[i])%3;R=(R*np.where(R[j]==2,2,1))%3;R=R[:,list(np.flatnonzero(R[j]))+list(np.flatnonzero(R[j]==0))]
  if deg[i]<14:continue
  q=sorted(X[tuple(w)] for w in R);cases+=[q,q[:-1]]
dummy=Path('/tmp/a373-projection2-dummy.cnf');dummy.write_text('p cnf 1 1\n1 0\n');res=[]
for f in ['/tmp/a373-direct-packing-lean.cnf','/tmp/a373-direct-binary-packing-lean.cnf']:
 t=time.monotonic();p=subprocess.Popen(['/tmp/a373-incremental-phase',str(dummy),f,'/tmp/a373-direct-packing.slots'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY';start=time.monotonic()-t;times=[];sts=[]
 for q in cases:
  t=time.monotonic();p.stdin.write('S 10 '+str(len(q))+' '+' '.join(map(str,q))+'\n');p.stdin.flush();rc,*_=map(int,p.stdout.readline().split());times.append(time.monotonic()-t);sts.append(rc)
 p.stdin.write('Q\n');p.stdin.flush();p.wait()
 print(f,'startup',start,'solve',sum(times),'total',start+sum(times),'sts',sts,'times',times,flush=True);res.append(sts)
assert res[0]==res[1] and all(x==20 for x in res[0])
