"""Prove one-addition obstructions once, use their cores to prune two-addition swap candidates."""
from fixed_projected_coloring import *
from fixed_projected_coloring import build as fixed
from mixed_projection_extension import run
from collections import Counter
from projected_ball_prune import prune
if __name__=='__main__':
 name=sys.argv[1];coords=sys.argv[2];cad=sys.argv[3];trim=sys.argv[4];lim=int(sys.argv[5]);maxn=int(sys.argv[6]);j=json.load(open(f'/tmp/a373-{name}-{coords}-full-swap-orbits.json'));P=set(j['P']);Gs=j['group'];C=j['orbits'];ct=Counter(a for d,x,y,m in C for a in (x,y));order=sorted(ct,key=lambda x:-ct[x]);allowed={x:set(P) for x in ct};records=json.load(open(f'/tmp/a373-{name}-{coords}-addcore-manifest.json'));oldN=len(records);t0=time.monotonic()
 for rec in records:
  x=rec['x'];q=set(rec['core'])
  for g in Gs:
   y=g[x]
   if y in allowed:allowed[y]&={g[a] for a in q if a!=x}
 C=[r for r in C if r[0] in allowed[r[1]] and r[0] in allowed[r[2]]]
 ct=Counter(a for d,x,y,m in C for a in (x,y));done={g[r['x']] for r in records for g in Gs};order=sorted(set(ct)-done,key=lambda x:-ct[x])
 remaining=sum(m for d,a,b,m in C)
 for i,x in enumerate(order[:maxn],oldN):
  # Complete 100 projections P+x; small standard coloring model.
  U=sorted(P|{x});W=[F[a] for a in U];R,Y=fixed(W);f=Path(f'/tmp/a373-{name}-{coords}-addcore2-{i}.cnf');R.dump(f);rc,ok,sec,o=run(f,cad,trim,lim)
  if rc==10:
   M={int(z) for l in o.read_text().splitlines() if l.startswith('v ') for z in l.split()[1:] if z!='0'};A=[]
   for a,y in zip(U,Y):
    s=tuple(next(t for t,z in enumerate(row) if z in M) for row in y);A.append(F[a]+s)
   assert len(A)==100 and all(sum(a!=b for a,b in zip(u,v))>=3 for u,v in itertools.combinations(A,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER verified');break
  if rc!=20:print(i,x,'capped',sec,flush=True);continue
  cf=f.with_suffix('.core');log=f.with_suffix('.corelog')
  with log.open('w') as z:subprocess.run([trim,str(f),str(f.with_suffix('.drat')),'-c',str(cf)],stdout=z,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in log.read_text()
  idx={(abs(int(v))-2)//6 for l in cf.read_text().splitlines() if not l.startswith(('p','c')) for v in l.split() if int(v) not in (-1,0,1)}
  q={U[a] for a in idx};assert x in q # original seed has valid ternary coloring
  C0,Y0=fixed([F[a] for a in sorted(q)]);gf=Path(f'/tmp/a373-{name}-{coords}-addcore2-{i}-literal.cnf');C0.dump(gf);rc2,ok2,sec2,o=run(gf,cad,trim,lim)
  if rc2!=20 or not ok2:print(i,x,'replay cap',rc2,flush=True);continue
  for g in Gs:
   y=g[x]
   if y in allowed:allowed[y]&={g[a] for a in q if a!=x}
  remaining=sum(m for d,a,b,m in C if d in allowed[a] and d in allowed[b])
  records.append(dict(x=x,core=sorted(q),verified=True,sec=sec,coresec=sec2,remaining=remaining))
  print(i,x,'core',len(q),'remaining',remaining,'sec',round(sec+sec2,4),flush=True)
  json.dump(records,open(f'/tmp/a373-{name}-{coords}-addcore-manifest.json','w'),indent=2)
 json.dump(dict(initial=sum(a[3] for a in C),remaining=[r for r in C if r[0] in allowed[r[1]] and r[0] in allowed[r[2]]],allowed={x:sorted(a) for x,a in allowed.items()}),open(f'/tmp/a373-{name}-{coords}-addcore-survivors.json','w'))
 print('final',len(records),'remaining',remaining,'time',time.monotonic()-t0,flush=True)
