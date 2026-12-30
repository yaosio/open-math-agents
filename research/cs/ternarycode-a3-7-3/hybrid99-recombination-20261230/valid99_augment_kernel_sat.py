"""Exact minimum augmentation of valid99: remove r, add r+1.
Independent edge kernel closure requires every removed base word hit
at least twice (if once, restore it and discard sole blocker, retaining
100 and reducing radius). All lower radii must have been excluded.
"""
import sys,json,time,subprocess,hashlib,itertools as I
from pathlib import Path
from cnf_counter import CNF
sys.setrecursionlimit(10000)
W=list(map(int,Path(sys.argv[1]).read_text().split()));assert len(set(W))==len(W)==99
r=int(sys.argv[2]);q=Path(sys.argv[3]).read_text().splitlines()
raw,initial,n,ie,de,rounds=map(int,q[0].split());V=list(map(int,q[1].split()));assert len(V)==n==len(q)-2
P=list(I.product(range(3),repeat=7));hd=lambda a,b:sum(x!=y for x,y in zip(P[a],P[b]))
assert all(hd(a,b)>=3 for a,b in I.combinations(W,2))
A=[sum(int(v,16)<<(64*j) for j,v in enumerate(l.split())) for l in q[2:]]
M=[{j for j,w in enumerate(W) if hd(x,w)<3} for x in V];assert all(m and len(m)<=r for m in M)
C=CNF(99);X=list(range(1,100));Y=[C.var() for x in V];C.exact(X,r);C.exact(Y,r+1)
for y,m in zip(Y,M):
 for j in m:C.add(-y,X[j])
for j in range(99):C.add(-X[j],C.count([z for z,m in zip(Y,M) if j in m],2))
for i,j in I.combinations(range(n),2):
 assert (A[i]>>j&1)==(A[j]>>i&1)
 if A[i]>>j&1:assert hd(V[i],V[j])>=3 and len(M[i]|M[j])<=r
 else:C.add(-Y[i],-Y[j])
out=Path(sys.argv[4]);C.dump(out);p=out.with_suffix('.drat.gz');o=out.with_suffix('.out');verify=out.with_suffix('.verify');t=time.monotonic()
with o.open('w') as f:rc=subprocess.run([sys.argv[5],'-q','-t','60',str(out),str(p)],stdout=f).returncode
sec=time.monotonic()-t;ok=False
if rc==20:
 with verify.open('w') as f:
  z=subprocess.Popen(['gzip','-dc',str(p)],stdout=subprocess.PIPE);v=subprocess.run([sys.argv[6],str(out),'-i'],stdin=z.stdout,stdout=f,stderr=subprocess.STDOUT);z.stdout.close();zr=z.wait()
 assert zr==v.returncode==0 and 's VERIFIED' in verify.read_text();ok=True
if rc==10:
 Q={int(x) for l in o.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:]};S=[w for j,w in enumerate(W) if X[j] not in Q]+[x for y,x in zip(Y,V) if y in Q]
 assert len(S)==len(set(S))==100 and all(hd(a,b)>=3 for a,b in I.combinations(S,2))
 Path('/tmp/a373-valid99-augment-ANSWER.txt').write_text('\n'.join(''.join(map(str,P[w])) for w in S)+'\n');print('ACTUAL100 VERIFIED')
res=dict(radius=r,target_additions=r+1,raw=raw,initial=initial,kernel=n,initial_edges=ie,final_edges=sum(a.bit_count() for a in A)//2,status=rc,verified=ok,sec=sec,cnf_sha256=hashlib.sha256(out.read_bytes()).hexdigest())
if p.exists():res['proof_sha256']=hashlib.sha256(p.read_bytes()).hexdigest()
print(json.dumps(res));out.with_suffix('.json').write_text(json.dumps(res))
