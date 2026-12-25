"""Enumerate distinct external conflict signatures of maximum block codes."""
import sys,json,time,itertools,random
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
src=sys.argv[1];i=int(sys.argv[2]);limit=int(sys.argv[3]);b=json.load(open(src))['old_blocks'][i]
W=b['words'];r=b['alpha'];V=set(W);X=sorted(set(range(2048))-V);pool=IDPool(start_from=2049);cnf=CNF()
def bad(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
for x,y in itertools.combinations(W,2):
 if bad(x,y):cnf.append([-x-1,-y-1])
cnf.extend(CardEnc.atleast([x+1 for x in W],bound=r,vpool=pool,encoding=EncType.seqcounter))
H=[]
for y in X:
 L=[x+1 for x in W if bad(x,y)]
 if not L:continue
 h=pool.id(('blocked',y));H.append((y,h));cnf.append(L+[-h]);cnf.extend([[-v,h]for v in L])
print('block',i,'vars',cnf.nv,'clauses',len(cnf.clauses),'signature bits',len(H),flush=True)
base={int(w,2)for w in Path('baseline-198.txt').read_text().split()}&V
rng=random.Random(789+i);st=time.monotonic();count=0
with Solver(name='cadical195',bootstrap_with=cnf)as s, open(f'configs-sat-{i}.txt','w')as f:
 def save(Z):
  assert len(Z)==r and all(not bad(x,y)for x,y in itertools.combinations(Z,2))
  f.write(' '.join(map(str,sorted(Z)))+'\n');f.flush()
  s.add_clause([-h if any(bad(x,y)for x in Z)else h for y,h in H])
 save(base);count+=1
 for t in range(limit-1):
  s.set_phases([x+1 if rng.random()<r/len(W)else -x-1 for x in W])
  s.conf_budget(20000);res=s.solve_limited()
  if res is not True:
   print('stop',res,'count',count,'seconds',time.monotonic()-st,flush=True);break
  Z={v-1 for v in s.get_model()if v>0 and v-1 in V};save(Z);count+=1
  if count%20==0:print('samples',count,'seconds',time.monotonic()-st,flush=True)
  if time.monotonic()-st>100:break
print('END',count,'seconds',time.monotonic()-st,flush=True)
