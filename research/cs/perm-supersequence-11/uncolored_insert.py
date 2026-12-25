"""Color-blind master + exact two-color subproblem with unsat-core cuts.
Each mirrored positive clause pair needs at least two inserted symbols in
the union of its two intervals. Each prefix/middle/suffix window needs
at least three special symbols to realize both orders. These are necessary,
not sufficient; the exact coloring stage uses all the gap CNF clauses.
"""
from pathlib import Path
import sys,itertools,time
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from single_insert import dp
from two_insert_gap import cuts

def positions(mask):
 while mask:
  b=mask&-mask;mask^=b;yield b.bit_length()-1

def solve(seq,a,b,target,budget=100000,maxround=300):
 st=time.monotonic();alphabet=sorted(set(seq)-{a,b});base=[v for v in seq if v not in(a,b)];L=len(base);span=L+1;M=(1<<len(alphabet))-1;mask=(1<<span)-1
 C,info=cuts(base,alphabet)
 if C is None:return False,None,'base impossible'
 P=IDPool();X=[[P.id(('occup',i,j))for j in range(3)]for i in range(span)];F=CNF()
 for row in X:F.extend([[-row[1],row[0]],[-row[2],row[1]]])
 # color-blind: non-order cuts represent two mirrored constraints;
 # intervals I,J are disjoint, so the chosen symbols satisfy >=2.
 raw=set()
 for c in C:
  if c>>(2*span)==0:raw.add((c&mask)|((c>>span)&mask))
 pure=[]
 for q in sorted(raw,key=lambda q:(q.bit_count(),q)):
  if not any(q&p==p for p in pure):pure.append(q)
 d=dp(base,alphabet);r=dp(base[::-1],alphabet);win=set()
 # Every partition including both new symbols needs at least 3 total
 # inserted occurrences in the common earliest-prefix/latest-suffix window.
 for S in range(M+1):
  f=d[S];rest=M^S;U=rest
  while True:
   g=L-r[U]
   if f<=g:win.add(((1<<(g-f+1))-1)<<f)
   if U==0:break
   U=(U-1)&rest
 wins=[]
 for q in sorted(win,key=lambda q:(q.bit_count(),q)):
  if not any(q&p==p for p in wins):wins.append(q)
 pure=[q for q in pure if not any(q&p==p for p in wins)] # demand3 subsumes demand2
 for q in pure:
  J=list(positions(q));F.append([X[i][0]for i in J])
  for i in J:F.append([-X[i][0],X[i][1]]+[X[j][0]for j in J if j!=i])
 for q in wins:
  F.extend(CardEnc.atleast([x for i in positions(q)for x in X[i]],bound=3,vpool=P,encoding=EncType.seqcounter))
 k=target-L
 if k<0:return False,None,'base too long'
 F.extend(CardEnc.atmost([x for row in X for x in row],bound=k,vpool=P,encoding=EncType.seqcounter))
 print('master',a,b,'cuts original',info,'demand2',len(pure),'demand3',len(wins),'vars',F.nv,'clauses',len(F.clauses),flush=True)
 G=[[]for _ in range(span)];g=0
 for v in seq:
  if v in(a,b):G[g].append(v)
  else:g+=1
 phases=[x if j<len(G[i])else -x for i,row in enumerate(X)for j,x in enumerate(row)]
 corestats=[]
 def label(occ):
  # 1-letter gap: A iff variable true. 2-letter gap: AB iff true.
  # 3-letter gap: both present and both orders. 0-letter: all absent.
  pool=IDPool();vars=[pool.id(('color',i))if k in(1,2)else 0 for i,k in enumerate(occ)];Lcnf=CNF();sels=[];idx={}
  for mask0 in C:
   z=mask0;cl=[];satisfied=False
   while z:
    bit=z&-z;z^=bit;i=bit.bit_length()-1;p=i%span;c=i//span;k=occ[p];v=vars[p]
    if k==0:continue
    if k==3 or (k==2 and c<2):satisfied=True;break
    if k==1 and c<2:cl.append(v if c==0 else -v)
    elif k==2 and c>=2:cl.append(v if c==2 else -v)
   if satisfied:continue
   h=pool.id(('selector',len(sels)));sels.append(h);idx[h]=mask0;Lcnf.append([-h]+cl)
  with Solver(name='cadical195',bootstrap_with=Lcnf)as t:
   q=t.solve(assumptions=sels)
   if q is False:
    U=0
    for v in t.get_core():U|=idx[v]
    loc=(U&mask)|((U>>span)&mask)|((U>>(2*span))&mask)|((U>>(3*span))&mask)
    return False,loc
   if q:
    T=set(v for v in t.get_model()if v>0);W=[]
    for i,k in enumerate(occ):
     if k==1:W.append(a if vars[i]in T else b)
     elif k==2:W.extend([a,b]if vars[i]in T else[b,a])
     elif k==3:W.extend([a,b,a])
     if i<len(base):W.append(base[i])
    assert len(W)<=target and dp(W,sorted(set(seq)))[-1]<=len(W)
    return True,W
 with Solver(name='cadical195',bootstrap_with=F)as s:
  s.set_phases(phases)
  for it in range(maxround+1):
   s.conf_budget(budget);q=s.solve_limited()
   if q is not True:return q,None,('rounds',it,'cores',corestats[:20],time.monotonic()-st)
   Z={v for v in s.get_model()if v>0};occ=[sum(v in Z for v in row)for row in X]
   t,res=label(occ)
   if t:return True,res,('rounds',it,'cores',corestats[:20],time.monotonic()-st)
   # A core depends only on occupancy counts at these gaps.
   # For each fixed count, at most 2 boundary literals suffice to
   # express "count differs"; unary occupancy is monotone.
   cl=[]
   for p in positions(res):
    h=occ[p]
    if h>0:cl.append(-X[p][h-1])
    if h<3:cl.append(X[p][h])
   s.add_clause(cl);corestats.append(res.bit_count())
   if it%20==0:print('round',it,'core gaps',res.bit_count(),'seconds',time.monotonic()-st,flush=True)
 return None,None,('round cap',maxround,time.monotonic()-st)

if __name__=='__main__':
 src=sys.argv[1];target=int(sys.argv[2]);a=int(sys.argv[3]);b=int(sys.argv[4]);budget=int(sys.argv[5])if len(sys.argv)>5 else 100000
 seq=list(map(int,Path(src).read_text().split()));r,W,info=solve(seq,a,b,target,budget)
 print(src,a,b,'target',target,'RESULT',r,'statistics',info,flush=True)
 if W:
  out=f'uncolored-{Path(src).stem}-{a}-{b}-{len(W)}.txt';Path(out).write_text(' '.join(map(str,W))+'\n');print(out,flush=True)
  if len(W)<=100 and len(set(W))==11:Path('answer-uncolored.txt').write_text(' '.join(map(str,W))+'\n')
