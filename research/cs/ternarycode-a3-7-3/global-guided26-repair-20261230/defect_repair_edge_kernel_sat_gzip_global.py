"""Exact radius-r minimum repair model from audited edge kernel.
Requires previous independently verified exclusion of all radii<r.
Kernel pruning preserves every minimum repair by inductive clique
witness. SAT actual witness independently verifies; UNSAT requires
checker replay and independently audited kernel.
"""
import sys,json,hashlib,time,itertools as I
from pathlib import Path
from cnf_counter import CNF
from mixed_projection_extension import run
sys.setrecursionlimit(10000)
W=list(map(int,Path(sys.argv[1]).read_text().split()));assert len(W)==100
r=int(sys.argv[2]);q=Path(sys.argv[3]).read_text().splitlines()
raw,initial,n,ie,de,rounds=map(int,q[0].split());V=list(map(int,q[1].split()));assert len(V)==n==len(q)-2
P=list(I.product(range(3),repeat=7));hd=lambda a,b:sum(x!=y for x,y in zip(P[a],P[b]))
bad=[(i,j) for i,j in I.combinations(range(100),2) if hd(W[i],W[j])<3];assert len(bad)==1;conflict=set(bad[0])
A=[sum(int(v,16)<<(64*j) for j,v in enumerate(l.split())) for l in q[2:]];assert all((a>>i&1)==0 and a.bit_length()<=n for i,a in enumerate(A))
M=[{j for j,w in enumerate(W) if hd(x,w)<3} for x in V];assert all(m and len(m)+(not(bool(m&conflict)))<=r for m in M)
C=CNF(100);X=list(range(1,101));Y=[C.var() for x in V]
C.add(*[X[i] for i in bad[0]]);C.exact(X,r);C.exact(Y,r)
for y,m in zip(Y,M):
 for j in m:C.add(-y,X[j])
for j in range(100):
 if j not in conflict:C.add(-X[j],C.count([z for z,m in zip(Y,M) if j in m],2))
for i,j in I.combinations(range(n),2):
 assert (A[i]>>j&1)==(A[j]>>i&1)
 if A[i]>>j&1:
  m=M[i]|M[j];assert hd(V[i],V[j])>=3 and len(m)+(not bool(m&conflict))<=r
 else:C.add(-Y[i],-Y[j])
# Every mask was independently certified globally, including isometries.
# Clause in repair variables: not all its actual words can be selected.
g={w:i for i,w in enumerate(W)};h={w:i for i,w in enumerate(V)};cuts=0
for q in json.load(open(sys.argv[8])):
 S=q['words']
 if sum(w not in g for w in S)>r or any(w not in g and w not in h for w in S):continue
 C.add(*[X[g[w]] if w in g else -Y[h[w]] for w in S]);cuts+=1
out=Path(sys.argv[4]);C.dump(out)
import subprocess,gzip
p=out.with_suffix('.drat.gz');s=out.with_suffix('.out');v=out.with_suffix('.verify')
t=time.monotonic()
with s.open('w') as log:rc=subprocess.run([sys.argv[5],'-q','-t',sys.argv[7],str(out),str(p)],stdout=log).returncode
sec=time.monotonic()-t;ok=False
if rc==20:
 with v.open('w') as log:
  z=subprocess.Popen(['gzip','-dc',str(p)],stdout=subprocess.PIPE)
  chk=subprocess.run([sys.argv[6],str(out),'-i'],stdin=z.stdout,stdout=log,stderr=subprocess.STDOUT);z.stdout.close();zr=z.wait()
 assert chk.returncode==0 and zr==0 and 's VERIFIED' in v.read_text();ok=True
row=dict(global_mask_cuts=cuts,budget=r,raw=raw,initial=initial,kernel=n,initial_edges=ie,pruned_edges=de,final_edges=sum(a.bit_count() for a in A)//2,rounds=rounds,nv=C.n,nc=len(C.C),status=rc,verified=ok,solve_sec=sec,cnf_sha256=hashlib.sha256(out.read_bytes()).hexdigest())
if p.exists():
 row['compressed_proof_sha256']=hashlib.sha256(p.read_bytes()).hexdigest()
 h=hashlib.sha256()
 with gzip.open(p,'rb') as f:
  while b:=f.read(1<<20):h.update(b)
 row['proof_sha256']=h.hexdigest()
print(json.dumps(row),flush=True);out.with_suffix('.json').write_text(json.dumps(row))
if rc==10:
 Q={int(x) for l in s.read_text().splitlines() if l.startswith('v ') for x in l[2:].split() if x!='0'};S=[w for j,w in enumerate(W) if X[j] not in Q]+[x for y,x in zip(Y,V) if y in Q];assert len(S)==100 and len(set(S))==100 and all(hd(x,y)>=3 for x,y in I.combinations(S,2));Path('/tmp/a373-new-anchor-defect-answer.txt').write_text('\n'.join(''.join(map(str,P[w])) for w in S)+'\n');print('ACTUAL SAT VERIFIED',flush=True)
