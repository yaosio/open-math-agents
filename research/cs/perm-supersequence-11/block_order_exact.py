"""Direct exact subset-universality CNF for fixed pivot-block counts.
Inspired by Davies 2026 pivot_formula.cpp, generalized to 11 letters;
independent code and recursive count pruning. All U literals are positive
sufficient conditions, each requiring witnesses for every possible last letter.
"""
import sys,time,itertools,json,functools
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.solvers import Solver
from block_templates import passes
from block_order_cegar import warm_order
from single_insert import dp

def solve(template,budget):
 rows=template['rows'];src,piv,typ=template['source'];n=len(rows[0]);M=(1<<n)-1;R=len(rows);st=time.monotonic()
 letter=[];group=[];blocks=[];perblock=[];copies=[[]for _ in range(n)];pivots=[]
 for g,row in enumerate(rows):
  block=[];by=[[]for _ in range(n)]
  for c,k in enumerate(row):
   for _ in range(k):i=len(letter);letter.append(c);group.append(2*g);block.append(i);by[c].append(i);copies[c].append(i)
  blocks.append(block);perblock.append(by)
  if g<R-1:pivots.append(len(letter));letter.append(n);group.append(2*g+1)
 P=IDPool();F=CNF();before={}
 def rel(i,j):
  if i==j:return False
  if group[i]!=group[j]:return group[i]<group[j]
  if letter[i]==letter[j]:return i<j
  return before[i,j]if i<j else -before[j,i]
 def neg(x):return not x if isinstance(x,bool)else -x
 def add(cl):
  if any(x is True for x in cl):return
  F.append([x for x in cl if x is not False])
 for B in blocks:
  for i,j in itertools.combinations(B,2):
   if letter[i]!=letter[j]:before[i,j]=P.id(('before',i,j))
  for i,j,k in itertools.combinations(B,3):
   x=rel(i,j);y=rel(j,k);z=rel(i,k)
   add([neg(x),neg(y),z]);add([x,y,neg(z)])
 bounds={}
 def counts(dir,t):
  k=(dir,t)
  if k in bounds:return bounds[k]
  C=[]
  for c in range(n):
   C.append(sum(rel(t,u)is not False if dir else rel(u,t)is not False for u in copies[c]))
  bounds[k]=C;return C
 @functools.lru_cache(None)
 def U(dir,t,S):
  if not S:return True
  C=counts(dir,t)
  if not passes(tuple(sorted(C[c]for c in range(n)if S>>c&1))):return False
  req=[]
  for c in range(n):
   if not S>>c&1:continue
   smaller=S^(1<<c);choices=[];pred=[];ok=False
   for q in (copies[c][::-1]if dir else copies[c]):
    b=rel(t,q)if dir else rel(q,t)
    if b is False:continue
    if b is True:pred.clear()
    pred.append((q,b))
   for q,b in pred:
    a=U(dir,q,smaller)
    if a is False:continue
    if a is True and b is True:ok=True;break
    if a is True:choices.append(b)
    elif b is True:choices.append(a)
    else:
     z=P.id(('and',dir,t,S,q));F.extend([[-z,a],[-z,b]]);choices.append(z)
   if ok:continue
   if not choices:return False
   req.append(choices)
  if not req:return True
  if len(req)==1 and len(req[0])==1:return req[0][0]
  v=P.id(('univ',dir,t,S))
  for L in req:F.append([-v]+L)
  return v
 add([U(True,pivots[0],M)]);add([U(False,pivots[-1],M)])
 for i in range(len(pivots)-1):
  for S in range(M+1):
   a=U(False,pivots[i],S)
   if a is not True:add([a,U(True,pivots[i+1],M^S)])
 print('template',typ,'blocks',[sum(x)for x in rows],'vars',F.nv,'clauses',len(F.clauses),'cache',U.cache_info(),'buildsec',time.monotonic()-st,flush=True)
 phases=[];o=warm_order(rows,src,piv)
 for g,B in enumerate(blocks):
  cur=[0]*n;order=[]
  for c in o[g]:order.append(perblock[g][c][cur[c]]);cur[c]+=1
  pos={i:j for j,i in enumerate(order)}
  for i,j in itertools.combinations(B,2):
   if (i,j)in before:phases.append(before[i,j]if pos[i]<pos[j]else -before[i,j])
 with Solver(name='cadical195',bootstrap_with=F)as s:
  s.set_phases(phases);s.conf_budget(budget);r=s.solve_limited()
  if r is True:
   Z=set(x for x in s.get_model()if x>0);W=[]
   for g,B in enumerate(blocks):
    def pred(t):
     return sum(v is True or (v is not False and (v in Z if v>0 else -v not in Z)) for u in B if u!=t for v in [rel(u,t)])
    W.extend(letter[t]+1 for t in sorted(B,key=pred))
    if g<R-1:W.append(n+1)
   assert len(W)==sum(map(sum,rows))+R-1 and dp(W,list(range(1,n+2)))[-1]<=len(W)
   return True,W,('seconds',time.monotonic()-st)
 return r,None,('seconds',time.monotonic()-st)
if __name__=='__main__':
 i=int(sys.argv[1]);budget=int(sys.argv[2]);T=json.load(open('block-survivors.json'))[i];r,w,I=solve(T,budget);print('RESULT',i,r,I,flush=True)
 if w:Path('answer-block-exact-'+str(i)+'.txt').write_text(' '.join(map(str,w))+'\n')
