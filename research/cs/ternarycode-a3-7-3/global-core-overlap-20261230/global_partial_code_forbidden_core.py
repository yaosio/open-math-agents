"""Unconditional forbidden actual-word partial-code masks.
For a valid fixed subset S of m words, any 100-code containing S must
choose 100-m compatible words from P(S)={w:d(w,s)>=3 for every s in S}.
Build exact residual clique feasibility on this typically tiny pool,
then independently DRAT check UNSAT. Unlike the original assumed
global SAT core, this proof has NO normalization or extra anchor
assumptions: every ambient isometric image forbidden unconditionally.
Greedy deletion minimization is exploratory; only final independently
verified cores are used. A cap never implies exclusion.
"""
import sys,itertools as I,json,time,subprocess,hashlib
from pathlib import Path
import numpy as np
from cnf_counter import CNF
sys.setrecursionlimit(10000)
W=np.array(list(I.product(range(3),repeat=7)),np.int8);D=np.count_nonzero(W[:,None]!=W[None,:],axis=2)
cad='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical';trim='/tmp/drat-trim/drat-trim';out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
def color_bound(P):
 Q=list(P);c=0
 while Q:
  ind=[];other=[]
  for x in Q:
   if all(D[x,y]<3 for y in ind):ind.append(x)
   else:other.append(x)
  Q=other;c+=1
 return c
def solve(S,secs,base,proof):
 S=sorted(set(S));assert len(S)<100 and all(D[x,y]>=3 for x,y in I.combinations(S,2))
 V=np.flatnonzero(np.all(D[:,S]>=3,axis=1)).tolist();k=100-len(S)
 C=CNF(len(V));C.add(C.count(list(range(1,len(V)+1)),k))
 for i,j in I.combinations(range(len(V)),2):
  if D[V[i],V[j]]<3:C.add(-i-1,-j-1)
 C.dump(base);o=base.with_suffix('.out');p=base.with_suffix('.drat.gz');t=time.monotonic()
 with o.open('w') as f:r=subprocess.run([cad,'-q','-t',str(secs),str(base)]+([str(p)] if proof else []),stdout=f).returncode
 if r==10:
  A={int(x) for l in o.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if x!='0'};Q=S+[w for i,w in enumerate(V,1) if i in A][:k]
  assert len(Q)==len(set(Q))==100 and all(D[x,y]>=3 for x,y in I.combinations(Q,2));Path('/tmp/a373-partial-core-ANSWER.txt').write_text('\n'.join(''.join(map(str,W[w])) for w in Q)+'\n');print('ACTUAL100 VERIFIED',flush=True);sys.exit(0)
 row=dict(size=len(S),pool=len(V),need=k,greedy_color=color_bound(V),nv=C.n,nc=len(C.C),status=r,sec=time.monotonic()-t,verified=False)
 if proof and r==20:
  with base.with_suffix('.verify').open('w') as f:
   z=subprocess.Popen(['gzip','-dc',str(p)],stdout=subprocess.PIPE);a=subprocess.run([trim,str(base),'-i'],stdin=z.stdout,stdout=f,stderr=subprocess.STDOUT);z.stdout.close();zr=z.wait()
  assert a.returncode==zr==0 and 's VERIFIED' in base.with_suffix('.verify').read_text()
  row['verified']=True;row['cnf_sha256']=hashlib.sha256(base.read_bytes()).hexdigest();row['compressed_proof_sha256']=hashlib.sha256(p.read_bytes()).hexdigest()
 return row
R=[]
for k,path in enumerate(sys.argv[2:]):
 S=list(map(int,Path(path).read_text().split()));print('core',k,'initial',len(S),flush=True);d=solve(S,20,out/f'core{k}-initial.cnf',True);print('initial',d,flush=True)
 if not d['verified']:continue
 # Greedy exact deletion trials, deterministic randomized order.
 rng=np.random.default_rng(7+k);order=list(S);rng.shuffle(order);n=0;unknown=0
 for x in order:
  Q=[w for w in S if w!=x]
  if not Q:continue
  z=solve(Q,2,out/'trial.cnf',False);n+=1
  if z['status']==20:S=Q;print('core',k,'shrank',len(S),'pool',z['pool'],flush=True)
  elif z['status']==0:unknown+=1
 row=solve(S,60,out/f'core{k}-final.cnf',True);print('FINAL',k,row,'trials',n,'unknown',unknown,flush=True)
 if row['verified']:row['words']=S;R.append(row);(out/'results.json').write_text(json.dumps(R))
print('END independently verified',len(R),flush=True)
