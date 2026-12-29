import sys,time,collections
from quotient_q3 import build,Solver,bad_pairs
k=int(sys.argv[1]);t=time.monotonic();F,V,cl,flags,canonical,demand=build(lazy=True,heavy_cuts=False,label_cuts=False)
print('orbit',k,'base clauses',len(cl),flush=True);added=set()
with Solver(name='cadical153',bootstrap_with=cl) as s:
 for i in range(60):
  s.conf_budget(40000);ans=s.solve_limited(assumptions=[flags[k]] if k>=0 else []);print(i,ans,'total sec',time.monotonic()-t,'clauses',len(cl),s.accum_stats(),flush=True)
  if not ans:break
  m=set(s.get_model());E=F|{e for e,x in V.items() if x in m};bad=bad_pairs(78,E);assert not any(u<6 or (6<=u<14 and v<30) for u,v in bad);assert not (set(bad)&added)
  assert max(collections.Counter(v for e in E for v in e).values())<=5
  print('bad',len(bad),flush=True)
  if not bad:
   path='/tmp/degdiam-solution-78.txt';open(path,'w').write('78 '+str(len(E))+'\n'+'\n'.join(f'{a} {b}' for a,b in sorted(E))+'\n');print('VALID',path);break
  lo=len(cl)
  # Add a small set of constraints sharing the worst root, then another
  # sample from remaining bad pairs. Actual missing pairs only.
  cnt=collections.Counter(v for e in bad for v in e)
  pairs=sorted(bad,key=lambda e:(-max(cnt[e[0]],cnt[e[1]]),e))[:60]
  for u,v in pairs:demand(u,v);added.add((u,v))
  s.append_formula(cl[lo:])
