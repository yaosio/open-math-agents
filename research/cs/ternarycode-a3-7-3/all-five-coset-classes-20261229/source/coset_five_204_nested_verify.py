"""Independent exact replay for last class204. Catalog of 12-word 5D
slices proved complete by blocking all21 translated codes; 3 normalized
representatives, each remaining 6D two-label pool fails target22."""
from itertools import product,combinations
from pathlib import Path
import json,time,subprocess
from cnf_counter import CNF
from binary_count import binsum,exact
from coset_five_normalization import P,base
J=json.load(open('/tmp/a373-coset-five-normalization.json'));T=base+[tuple(J[204]['type'])];H=[P[k] for k in J[204]['s']];outer,inner=6,5
ret=[j for j in range(7) if j not in (outer,inner)];G=[H[j] for j in ret];F=list(product(range(3),repeat=5));zero=(0,)*3
def syn(w):return tuple(sum(a*b[j] for a,b in zip(w,G))%3 for j in range(3))
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
assert len(set(map(syn,F)))==27
K=[w for w in F if syn(w)==zero];assert len(K)==9
A=[[w for w in F if add(syn(w),tuple(a*x%3 for x in H[inner])) in T] for a in (0,1,2)];assert list(map(len,A))==[45]*3
J2=json.load(open('/tmp/a373-coset-five-204-nested-6-5.json'));B=J2['results'];assert all(r['rc']==20 for r in B) and len(B)==3
R=[tuple(tuple(w) for w in r['words']) for r in B];assert all(len(X)==12 and set(X)<=set(A[0]) and all(hd(a,b)>=3 for a,b in combinations(X,2)) for X in R)
S=set();sizes=[]
for X in R:
 O={tuple(sorted(add(w,t) for w in X)) for t in K};assert not O&S;S.update(O);sizes.append(len(O))
assert len(S)==21
print('catalog',len(S),'orbit sizes',sizes,flush=True)
def proof(name,V,k,exclude=()):
 C=CNF(0);X={w:C.var() for w in V};exact(C,binsum(C,list(X.values())),k)
 for a,b in combinations(V,2):
  if hd(a,b)<3:C.add(-X[a],-X[b])
 for q in exclude:C.add(*[-X[w] for w in q])
 f=Path('/tmp/a373-coset-five-204-verify-'+name+'.cnf');C.dump(f);pr=f.with_suffix('.drat');o=f.with_suffix('.out');t=time.monotonic()
 with o.open('w') as z:rc=subprocess.run(['/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical','-q','-t','10',str(f),str(pr)],stdout=z).returncode
 assert rc==20
 q=subprocess.run(['/tmp/drat-trim/drat-trim',str(f),str(pr)],capture_output=True,text=True);assert 's VERIFIED' in q.stdout
 f.with_suffix('.verify').write_text(q.stdout+'\n'+q.stderr)
 print(name,'pool',len(V),'target',k,'vars',C.n,'clauses',len(C.C),'DRAT VERIFIED',time.monotonic()-t,flush=True)
proof('13',A[0],13)
proof('blocked12',A[0],12,sorted(S))
for j,X in enumerate(R):
 V=[(a,)+w for a in (1,2) for w in A[a] if all(hd((a,)+w,(0,)+x)>=3 for x in X)]
 proof('extend'+str(j),V,22)
print('class204 independently excluded: every 34-code requires one 12-code; all21 covered and three extensions impossible')
