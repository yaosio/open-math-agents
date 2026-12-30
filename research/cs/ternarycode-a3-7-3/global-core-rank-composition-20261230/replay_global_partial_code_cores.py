"""Rebuild every residual-clique proof independently from fixed word lists.
Usage: python replay_global_partial_code_cores.py results.json cadical drat-trim
The cnf_counter.py shared builder is required; each proof regenerated and
checked in a temporary directory. The recorded CNF digest must match exactly.
"""
import sys,itertools as I,json,hashlib,subprocess,tempfile
from pathlib import Path
from cnf_counter import CNF
sys.setrecursionlimit(10000)
W=list(I.product(range(3),repeat=7))
def d(a,b):return sum(x!=y for x,y in zip(W[a],W[b]))
R=json.load(open(sys.argv[1]));cad=sys.argv[2];trim=sys.argv[3]
for j,r in enumerate(R):
 S=sorted(r['words']);assert len(S)==len(set(S))==r['size'] and all(d(a,b)>=3 for a,b in I.combinations(S,2))
 P=[w for w in range(len(W)) if all(d(w,s)>=3 for s in S)];k=100-len(S)
 assert len(P)==r['pool'] and k==r['need']
 C=CNF(len(P));C.add(C.count(list(range(1,len(P)+1)),k))
 for i,l in I.combinations(range(len(P)),2):
  if d(P[i],P[l])<3:C.add(-i-1,-l-1)
 with tempfile.TemporaryDirectory(prefix='a373-core-replay-',dir='.') as tmp:
  p=Path(tmp)/'proof.cnf';C.dump(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==r['cnf_sha256']
  gz=p.with_suffix('.drat.gz');z=subprocess.run([cad,'-q','-t','120',str(p),str(gz)],capture_output=True,text=True)
  assert z.returncode==20,z.stdout+z.stderr
  proc=subprocess.Popen(['gzip','-dc',str(gz)],stdout=subprocess.PIPE)
  v=subprocess.run([trim,str(p),'-i'],stdin=proc.stdout,capture_output=True,text=True);proc.stdout.close();assert proc.wait()==v.returncode==0 and 's VERIFIED' in v.stdout
  print(j,'verified',len(S),'pool',len(P),'cap',k-1,'cnf',r['cnf_sha256'],flush=True)
print('All',len(R),'independent residual proofs verified.')
