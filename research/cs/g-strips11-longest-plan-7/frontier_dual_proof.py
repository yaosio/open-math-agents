#!/usr/bin/env python3
"""Exact dual SAT+DRUP experiment. Independently verify each added clause
via Minisat22 unit propagation, without trusting Glucose's UNSAT verdict.
Deletion lines ignored safely. Only verified RUP contradiction counted.
This is ordinary computational evidence, not Lean/LTS submission."""
import argparse,threading,time,gzip,os
from pysat.solvers import Solver
from frontier_dual_sat_struct import encode,read_checkpoint,graph,distances,bits

def verify(F,proof):
 with Solver(name='m22',bootstrap_with=F.clauses)as v:
  if not v.propagate()[0]:return True,0
  count=0
  for line in proof:
   line=line.strip()
   if not line or line.startswith('d '):continue
   data=list(map(int,line.split()))
   if not data or data[-1]!=0:raise ValueError(line)
   cl=data[:-1]
   if any(x==0 or abs(x)>F.nv for x in cl):raise ValueError(line)
   if v.propagate(assumptions=[-x for x in cl])[0]:return False,count
   count+=1;v.add_clause(cl)
   if not cl:return True,count
  return not v.propagate()[0],count

def main(a):
 n,L,g,states=read_checkpoint(a.file)
 for idx in a.idx:
  A,C=states[idx];t=time.monotonic();enc=encode(n,L,g,A,C)
  if enc is None:print('index',idx,'immediate exact bound exclusion',flush=True);continue
  F,act=enc
  with Solver(name='g4',bootstrap_with=F.clauses,with_proof=True)as s:
   timer=threading.Timer(a.seconds,s.interrupt);timer.daemon=True;timer.start()
   try:res=s.solve_limited(expect_interrupt=True)
   finally:timer.cancel()
   solve_time=time.monotonic()-t
   if res is True:
    model=set(s.get_model());chosen=[0]*(2*n)
    for (p,e),v in act.items():
     if v in model:chosen[e]|=1<<p
    d=distances(graph(n,chosen)[0],0)[g];assert d==L
    for e in range(2*n):assert chosen[e]&~A[e]==0 and all(c&chosen[e]for c in C[e])
    def lit(p):return ('+'if p&1 else '-')+str(p//2+1)
    f='answer-dual-proof-'+str(os.getpid())+'.txt'
    with open(f,'w')as o:
     print('vars',n,file=o)
     for e in range(2*n):
      for p in bits(chosen[e]):print('action',lit(p),lit(e),file=o)
     print('start','0'*n,file=o);print('goal',format(g,f'0{n}b')[::-1],file=o)
    print('FOUND',L,'answer',f,flush=True);return
   if res is False:
    proof=s.get_proof();v=time.monotonic();ok,count=verify(F,proof)
    print('index',idx,'UNSAT','verified',ok,'RUP steps',count,'solve',round(solve_time,3),'verify',round(time.monotonic()-v,3),'vars',F.nv,'cnf',len(F.clauses),flush=True)
    if ok and a.save:
     with gzip.open(f'dual-proof-{g}-{idx}.drup.gz','wt')as f:f.write('\n'.join(proof)+'\n')
   else:print('index',idx,'UNKNOWN','solve',round(solve_time,3),'vars',F.nv,'cnf',len(F.clauses),flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--file',required=True);p.add_argument('--idx',type=int,nargs='+',required=True);p.add_argument('--seconds',type=float,default=15);p.add_argument('--save',action='store_true');main(p.parse_args())
