"""Exact small SAT model of all six cells adjacent to a largest-fiber anchor.
Independent min-distance3 within a cell, ≥2 between neighbors on the
same prefix axis, distinct tails across different axes. All tail words
lie outside anchor radius-one balls. Optimize total shell population.
"""
import itertools as I,json,sys,subprocess,pathlib,re,time
from cnf_counter import CNF
data=json.load(open(sys.argv[1]));where=pathlib.Path(sys.argv[2]);where.mkdir(exist_ok=True);exe=sys.argv[3]
out=[]
for r in data:
 i,H,V=r['id'],r['H'],r['holes'];n=len(V);cap=max(j for j,x in enumerate(r['clique_counts']) if x);ub=min(n,6*cap)
 for target in range(ub,0,-1):
  C=CNF(6*n);x=lambda j,k:j*n+k+1
  for k in range(n):
   for a,b in I.combinations(range(6),2):C.add(-x(a,k),-x(b,k))
  for k,l in I.combinations(range(n),2):
   d=sum(a!=b for a,b in zip(V[k],V[l]))
   if d<3:
    for a in range(6):C.add(-x(a,k),-x(a,l))
   if d==1:
    for a in range(0,6,2):
     C.add(-x(a,k),-x(a+1,l));C.add(-x(a,l),-x(a+1,k))
  U=[[C.count([x(j,k) for k in range(n)],h) for h in range(1,cap+2)] for j in range(6)]
  for u in U:C.add(-u[-1])
  for j in range(0,6,2):
   for k in range(cap):C.add(-U[j+1][k],U[j][k]) # orient pair, no loss
  G=[u[:-1] for u in U]
  while len(G)>1:
   G.sort(key=len);G=[C.merge_unary(G[0],G[1],target)]+G[2:]
  C.add(G[0][target-1])
  p=where/f'anchor{i}-target{target}.cnf';proof=where/f'anchor{i}-target{target}.drat';C.dump(p)
  t=time.monotonic();res=subprocess.run([exe,'--quiet','-t','20',str(p),str(proof)],text=True,capture_output=True);elapsed=time.monotonic()-t
  print('anchor',i,'H',H,'target',target,'result',res.returncode,'sec',round(elapsed,3),flush=True)
  if res.returncode==10:
   vals=set(int(v) for line in res.stdout.splitlines() if line.startswith('v ') for v in line.split()[1:] if int(v)>0)
   S=[(j,k) for j in range(6) for k in range(n) if x(j,k) in vals];assert len(S)>=target
   for (a,k),(b,l) in I.combinations(S,2):
    d=sum(x!=y for x,y in zip(V[k],V[l]))
    assert d+(0 if a==b else 1 if a//2==b//2 else 2)>=3
   assert all(sum(a==j for a,k in S)<=cap for j in range(6))
   out.append(dict(id=i,H=H,upper_before=ub,feasible=len(S),witness=S));proof.unlink(missing_ok=True);p.unlink();break
  elif res.returncode==20:
   out.append(dict(id=i,H=H,excluded_target=target,proof=str(proof),cnf=str(p)))
  else:out.append(dict(id=i,H=H,unknown_target=target));proof.unlink(missing_ok=True);p.unlink();break
json.dump(out,open(where/'manifest.json','w'),indent=2)
