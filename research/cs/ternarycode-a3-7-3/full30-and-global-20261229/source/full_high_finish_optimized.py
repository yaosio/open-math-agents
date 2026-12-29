"""Exact t=32 tests: 32 full fibers, anchor singleton/nonfull word at 0, three extra words."""
from full33_fixed_occupancy import *
from collections import defaultdict
from full_high_extra_screen_precomputed import bounds
def read32(t):
 S=set();C=set()
 for l in open(f'/tmp/a373-full{t}-component-sym-feasible.txt'):
  a,b,c,w=map(int,l.split());Q=tuple(i for i in range(81) if (a,b,c)[i//27]>>(i%27)&1)
  assert len(Q)==t and 0 not in Q
  S.add(Q);C.add(canonical(Q))
 print('join rows',len(S),'rooted canonical classes',len(C),flush=True)
 return sorted(C)
def build32(Q):
 C,X=build(Q);S=set(Q);M={};groups=defaultdict(list);ub,U=bounds(S,len(Q));assert U is not None
 for i in range(81):
  if i in S or U[i]==0:continue
  for p in range(27):
   w=P[p]+T[i]
   if hd(w,(0,)*7)>=3:
    M[w]=C.var();groups[i].append(M[w])
 C.exact_groups([[v] for v in M.values()],99-3*len(Q))
 for i,g in groups.items():C.atmost(g,U[i])
 # Two extra words conflict if a common radius-one center exists.
 B=defaultdict(list)
 for w,x in M.items():
  B[w].append(x)
  for j in range(7):
   for a in range(3):
    if a!=w[j]:B[w[:j]+(a,)+w[j+1:]].append(x)
 C0=set()
 for q in B.values():C0.update(tuple(sorted((a,b))) for a,b in combinations(q,2))
 for a,b in C0:C.add(-a,-b)
 for w,x in M.items():
  pp=w[:3];i=ti[w[3:]]
  for j in Q:
   d=D[i][j]
   if d>=3:continue
   for k,y in X[j].items():
    if any(hd(pp,P[a])+d<3 for a in L[k]):C.add(-x,-y)
 return C,X,M
if __name__=='__main__':
 t=int(sys.argv[1]);cad,trim=sys.argv[2:4];rep=read32(t);json.dump(rep,open(f'/tmp/a373-full{t}-fixed-classes.json','w'));old=Path(f'/tmp/a373-full{t}-fixed-manifest.json');results=json.loads(old.read_text()) if old.exists() else [];assert all(r['case']==i for i,r in enumerate(results));t0=time.monotonic()
 for k,Q in enumerate(rep):
  if k<len(results):continue
  C,X,M=build32(Q);f=Path(f'/tmp/a373-full{t}-fixed-{k}.cnf');C.dump(f);pr=f.with_suffix('.drat');o=f.with_suffix('.out');v=f.with_suffix('.verify');tt=time.monotonic()
  with o.open('w') as a:rc=subprocess.run([cad,'-q','-t','10',str(f),str(pr)],stdout=a).returncode
  if rc==10:
   vals=set(int(x) for l in o.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0);W=[(0,)*7]
   for i,g in X.items():
    for j,x in g.items():
     if x in vals:W.extend(P[a]+T[i] for a in L[j])
   W.extend(w for w,x in M.items() if x in vals)
   assert len(W)==100 and all(hd(a,b)>=3 for a,b in combinations(W,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',flush=True);break
  if rc==20:
   with v.open('w') as a:subprocess.run([trim,str(f),str(pr)],stdout=a,stderr=subprocess.STDOUT)
   assert 's VERIFIED' in v.read_text()
  results.append(dict(case=k,rc=rc,seconds=time.monotonic()-tt,vars=C.n,clauses=len(C.C),verified=rc==20))
  print(k,rc,round(results[-1]['seconds'],3),flush=True);json.dump(results,open(f'/tmp/a373-full{t}-fixed-manifest.json','w'))
 print('total',len(results),'verified',sum(r['verified'] for r in results),'time',time.monotonic()-t0,flush=True)
