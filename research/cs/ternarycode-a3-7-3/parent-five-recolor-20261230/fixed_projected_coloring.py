"""Small geometry-only coloring CNF for fixed projected 100-set."""
from pathlib import Path
import itertools,sys,subprocess,time,json
from cnf_counter import CNF
F=list(itertools.product(range(3),repeat=5))
def build(W):
 C=CNF(0);Y=[[[C.var() for _ in range(3)] for _ in range(2)] for w in W];edge=None
 for y in Y:
  for row in y:
   C.add(*row)
   for a,b in itertools.combinations(row,2):C.add(-a,-b)
 for i,j in itertools.combinations(range(len(W)),2):
  d=sum(a!=b for a,b in zip(W[i],W[j]))
  if d==1:
   if edge is None:edge=i,j
   for c in range(2):
    for t in range(3):C.add(-Y[i][c][t],-Y[j][c][t])
  elif d==2:
   for a,b in itertools.product(range(3),repeat=2):C.add(-Y[i][0][a],-Y[j][0][a],-Y[i][1][b],-Y[j][1][b])
 if edge:
  i,j=edge
  for c in range(2):C.add(Y[i][c][0]);C.add(Y[j][c][1])
 return C,Y
if __name__=='__main__':
 name=sys.argv[1];coords=sys.argv[2];cad=sys.argv[3];trim=sys.argv[4];lim=int(sys.argv[5]);j=json.load(open(f'/tmp/a373-{name}-{coords}-swap-orbits.json'));P=set(j['P'])
 old=json.load(open(f'/tmp/a373-{name}-{coords}-group-manifest.json'))
 todo=[r for g in old if g['status']!=20 for r in g['patterns']]
 un=[(r['d'],r['x'],r['y']) for r in json.load(open(f'/tmp/a373-{name}-{coords}-fixed-swap-manifest.json')) if r['status']!=20]
 todo.sort(key=lambda r:tuple(r[:3]) not in un)
 result=[];covered=sum(r[3] for g in old if g['status']==20 for r in g['patterns']);t0=time.monotonic()
 for i,(d,x,y,m) in enumerate(todo):
  W=[F[a] for a in sorted(P-{d}|{x,y})];C,Y=build(W)
  f=Path(f'/tmp/a373-{name}-{coords}-direct-{i}.cnf');r=f.with_suffix('.drat');o=f.with_suffix('.out');v=f.with_suffix('.verify');C.dump(f)
  t=time.monotonic()
  with o.open('w') as out:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(r)],stdout=out).returncode
  st=time.monotonic()-t;ok=False
  if rc==20:
   with v.open('w') as out:subprocess.run([trim,str(f),str(r)],stdout=out,stderr=subprocess.STDOUT)
   assert 's VERIFIED' in v.read_text();ok=True;covered+=m
  elif rc==10:
   M={int(z) for l in o.read_text().splitlines() if l.startswith('v ') for z in l.split()[1:] if z!='0'};A=[]
   for p,yy in zip(W,Y):
    s=[next(t for t,z in enumerate(row) if z in M) for row in yy];w=[0]*7
    for a,b in zip(j['coords'],s):w[a]=b
    for a,b in zip([a for a in range(7) if a not in j['coords']],p):w[a]=b
    A.append(w)
   assert len(A)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in itertools.combinations(A,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER!',flush=True);break
  result.append(dict(d=d,x=x,y=y,mult=m,status=rc,verified=ok,sec=st,nv=C.n,clauses=len(C.C)))
  print(i,d,x,y,rc,ok,round(st,3),'covered',covered,'vars',C.n,flush=True)
  json.dump(result,open(f'/tmp/a373-{name}-{coords}-direct-manifest.json','w'),indent=2)
 print('total',covered,time.monotonic()-t0,flush=True)
