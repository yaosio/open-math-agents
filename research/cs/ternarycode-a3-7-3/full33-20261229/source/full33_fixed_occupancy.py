"""Test every t33 occupancy shape from the complete compatible-layer join via exact literal SAT."""
from full33_triple_search import *
from itertools import permutations
from collections import Counter
import os
D=[[hd(a,b) for b in T] for a in T]
G=[tuple(ti[tuple(y[j]*s%3 for j,s in zip(pp,ss))] for y in T) for pp in permutations(range(4)) for ss in product((1,2),repeat=4)]
G3=[tuple(ti[(y[0],)+tuple(y[j]*s%3 for j,s in zip(pp,ss))] for y in T) for pp in permutations((1,2,3)) for ss in product((1,2),repeat=3)]
def translate(Q,g):return tuple(sorted(g[i] for i in Q))
def canonical(Q):return min(translate(Q,g) for g in G)
def read():
 S=set();C=set()
 for l in open('/tmp/a373-full33-layer-join-reps.txt'):
  a,b,c,w=map(int,l.split());Q=tuple(i for i in range(81) if (a,b,c)[i//27]>>(i%27)&1)
  assert len(Q)==33 and 0 not in Q
  # Exported row is weighted by the orbit of its largest layer, not of the whole row.
  # For deduplication only canonicalize full occupancy; no need to expand incomplete orbit.
  S.add(Q);C.add(canonical(Q))
 print('join rows',len(S),'rooted canonical classes',len(C),flush=True)
 return sorted(C)
def build(Q):
 C=CNF(0);X={}
 for i in Q:
  ok=[j for j,l in enumerate(L) if all(hd(P[v]+T[i],(0,)*7)>=3 for v in l)]
  X[i]={j:C.var() for j in ok};C.add(*X[i].values())
  for a,b in combinations(X[i].values(),2):C.add(-a,-b)
 for i,k in combinations(Q,2):
  d=D[i][k]
  if d>=3:continue
  for j,x in X[i].items():
   for h,y in X[k].items():
    if any(hd(P[a],P[b])+d<3 for a in L[j] for b in L[h]):C.add(-x,-y)
 return C,X
if __name__=='__main__':
 cad,trim=sys.argv[1:3];rep=read();json.dump(rep,open('/tmp/a373-full33-fixed-classes.json','w'));results=[];t0=time.monotonic()
 for k,Q in enumerate(rep):
  C,X=build(Q);f=Path(f'/tmp/a373-full33-fixed-{k}.cnf');C.dump(f);pr=f.with_suffix('.drat');o=f.with_suffix('.out');v=f.with_suffix('.verify');t=time.monotonic()
  with o.open('w') as a:rc=subprocess.run([cad,'-q','-t','10',str(f),str(pr)],stdout=a).returncode
  if rc==10:
   M=set(int(x) for l in o.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0);W=[(0,)*7]
   for i,g in X.items():
    for j,x in g.items():
     if x in M:W.extend(P[a]+T[i] for a in L[j])
   assert len(W)==100 and all(hd(a,b)>=3 for a,b in combinations(W,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',flush=True);break
  if rc==20:
   with v.open('w') as a:subprocess.run([trim,str(f),str(pr)],stdout=a,stderr=subprocess.STDOUT)
   assert 's VERIFIED' in v.read_text()
  results.append(dict(case=k,rc=rc,seconds=time.monotonic()-t,vars=C.n,clauses=len(C.C),verified=rc==20))
  print(k,rc,round(results[-1]['seconds'],3),flush=True);json.dump(results,open('/tmp/a373-full33-fixed-manifest.json','w'))
 print('total',len(results),'verified',sum(r['verified'] for r in results),'time',time.monotonic()-t0,flush=True)
