"""Complete R=2 anchor family: choose one of all 92 exact 34-section
one-excess isometry types. The other two layers each have 33 words and
all pair cells3/4. The other special triple is free to be any disjoint
triple in the remaining axes and any symbol tuple. A SAT model is a real100.
"""
from itertools import combinations,product
from collections import Counter,defaultdict
from pathlib import Path
from cnf_counter import CNF
import sys,subprocess,time
W=list(product(range(3),repeat=6));hd=lambda a,b:sum(x!=y for x,y in zip(a,b));L=[list(map(int,l.split())) for l in Path('/tmp/a373-astra-one-excess-r2-types.txt').read_text().splitlines()];assert len(L)==92
cad='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical';drat='/tmp/drat-trim/drat-trim'
for idx in map(int,sys.argv[1:-1]):
 sec=int(sys.argv[-1]);A=[W[i] for i in L[idx]];assert len(set(A))==34;marks=[]
 for T in combinations(range(6),2):
  a=Counter(tuple(w[i] for i in T) for w in A);assert len(a)==9 and all(3<=v<=5 for v in a.values());marks += [(T,y) for y,q in a.items() if q==5]
 assert len(marks)==1;mark,ms=marks[0];pool=[w for w in W if all(hd(w,v)>=2 for v in A)];assert len(pool)==287
 C=CNF(0);X={(i,w):C.var() for i in (1,2) for w in pool}
 for (i,w),(j,v) in combinations(X,2):
  if hd(w,v)+(i!=j)<3:C.add(-X[i,w],-X[j,v])
 marg={}
 for i in (1,2):
  for T in combinations(range(6),2):
   d=defaultdict(list)
   for w in pool:d[tuple(w[k] for k in T)].append(X[i,w])
   f=[]
   for y in product(range(3),repeat=2):
    q=d[y];u=[C.count(q,k) for k in range(1,5)];C.add(u[2]);C.atmost(q,4);marg[i,T,y]=u;f.append(u[3])
   C.exact(f,6)
 n={};base={}
 for j in range(6):
  k=next(x for x in range(6) if x!=j);T=tuple(sorted((j,k)));s=T.index(j)
  for a in range(3):
   q=[marg[i,T,(a,b) if s==0 else (b,a)] for i in(1,2) for b in range(3)];u=[]
   for v in q:u=C.merge_unary(u,v,38)
   n[j,a]=u;base[j,a]=sum(w[j]==a for w in A)
 def at(j,a,k):
  k-=base[j,a];u=n[j,a];return C.true if k<=0 else -C.true if k>len(u) else u[k-1]
 def fix(j,a,k,z=None):
  if z is None:C.add(at(j,a,k));C.add(-at(j,a,k+1))
  else:C.add(-z,at(j,a,k));C.add(-z,-at(j,a,k+1))
 for j,a in zip(mark,ms):
  for b in range(3):fix(j,b,34 if b==a else 33)
 sel=[];where=[]
 for T in combinations(range(6),3):
  d=defaultdict(list);a=Counter(tuple(w[k] for k in T) for w in A);allowed=not set(T)&set(mark)
  for w in pool:
   y=tuple(w[k] for k in T);d[y].extend([X[1,w],X[2,w]])
  for y in product(range(3),repeat=3):
   q=d[y];k0=a[y];assert k0<=3;C.add(C.count(q,3-k0));C.atmost(q,5-k0 if allowed else 4-k0)
   if allowed:
    z=C.count(q,5-k0);sel.append(z);where.append((T,y,z))
    for j,b in zip(T,y):
     for v in range(3):fix(j,v,34 if v==b else 33,z)
 C.exact(sel,1)
 path=Path(f'/tmp/a373-r2-34-anchor-{idx}.cnf');C.dump(path);proof=path.with_suffix('.drat');print('anchor',idx,'vars',C.n,'clauses',len(C.C),'marked',marks,flush=True);t=time.monotonic();p=subprocess.run([cad,'-t',str(sec),str(path),str(proof)],capture_output=True,text=True);print('anchor',idx,'rc',p.returncode,'secs',time.monotonic()-t,flush=True);Path(str(path)+'.satlog').write_text(p.stdout+p.stderr)
 if p.returncode==10:
  vals={int(x) for l in p.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0};Q=[(0,)+w for w in A]+[(i,)+w for (i,w),x in X.items() if x in vals];assert len(Q)==len(set(Q))==100 and all(hd(a,b)>=3 for a,b in combinations(Q,2));Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in Q)+'\n');print('REAL ANSWER verified',flush=True);break
 if p.returncode==20:
  v=subprocess.run([drat,str(path),str(proof)],capture_output=True,text=True);assert v.returncode==0 and 's VERIFIED' in v.stdout;Path(str(path)+'.verify').write_text(v.stdout);print('anchor',idx,'VERIFIED UNSAT',flush=True)
 else:print('anchor',idx,'UNKNOWN',flush=True)
