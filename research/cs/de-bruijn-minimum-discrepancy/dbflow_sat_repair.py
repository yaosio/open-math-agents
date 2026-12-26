"""Exact SAT repair of near-balanced one-edge-per-word choice.
Selective freeze assumptions are released by inconsistency cores.
A successful result independently verifies all windows and discrepancy.
"""
import sys,time,json
from collections import defaultdict,Counter
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from pathlib import Path
inp=sys.argv[1]; n,k=map(int,inp.split('-')[1:3])
with open(inp) as f:
 V,M,L=map(int,f.readline().split()); E=[tuple(map(int,l.split())) for l in f]
score,*sel=map(int,Path(sys.argv[2]).read_text().split())
assert len(sel)==L
lab=[[] for _ in range(L)]; ins=[[] for _ in range(V)];outs=[[] for _ in range(V)]
for i,(a,b,l,c) in enumerate(E,1):
 lab[l].append(i);outs[a].append(i);ins[b].append(i)
sel=[i+1 for i in sel]; assert all(sel[i] in Ls for i,Ls in enumerate(lab))
bal=[0]*V
for i in sel:a,b,_,_=E[i-1];bal[a]+=1;bal[b]-=1
assert sum(x*x for x in bal)==score
pool=IDPool(start_from=M+1);cnf=[]
for x in lab:cnf+=CardEnc.equals(x,1,vpool=pool,encoding=EncType.seqcounter).clauses
# Equate exact in/out counts (same method as previous checked SAT encoder).
def total(X,k):
 if not X:return []
 cur=[X[0]]
 for x in X[1:]:
  nxt=[]
  for r in range(min(len(cur)+1,k)):
   z=pool.id();nxt.append(z)
   if r==0:a=cur[0];cnf.extend([[-a,z],[-x,z],[-z,a,x]])
   elif r==len(cur):a=cur[-1];cnf.extend([[-z,a],[-z,x],[-a,-x,z]])
   else:a,b=cur[r],cur[r-1];cnf.extend([[-a,z],[-b,-x,z],[-z,a,b],[-z,a,x]])
  cur=nxt
 return cur
for a,b in zip(ins,outs):
 kk=min(len(a),len(b))
 if not kk:cnf.extend([[-z] for z in a+b]);continue
 A=total(a,kk+1);B=total(b,kk+1)
 for x,y in zip(A[:kk],B[:kk]):cnf.extend([[-x,y],[-y,x]])
 if len(A)>kk:cnf.append([-A[kk]])
 if len(B)>kk:cnf.append([-B[kk]])
free={E[x-1][2] for v in range(V) if bal[v] for x in ins[v]+outs[v]}
frozen={sel[l] for l in range(L) if l not in free}
print('initial',score,'free',len(free),'frozen',len(frozen),flush=True)
st=time.perf_counter()
with Solver(name='cadical195',bootstrap_with=cnf) as S:
 for it in range(200):
  S.conf_budget(15000);ok=S.solve_limited(assumptions=list(frozen))
  if ok is False:
   core=S.get_core()
   if not core:print('UNSAT whole box');break
   # release a conflict core, preferring small changes without an arbitrary radius
   # remove 1/4 of a larger core, all small cores
   core=sorted(core,key=lambda x: len(lab[E[x-1][2]]),reverse=True)
   frozen.difference_update(core[:max(4,len(core)//4)])
  elif ok is None:
   # fixed cap rather than waiting forever; expand deterministically
   frozen.difference_update(sorted(frozen,key=lambda x:len(lab[E[x-1][2]]),reverse=True)[:max(8,len(frozen)//8)])
  else:
   model=set(S.get_model());chosen=[i for i in range(1,M+1) if i in model];assert len(chosen)==L
   adj=defaultdict(list);un=defaultdict(set)
   for i in chosen:a,b,l,c=E[i-1];adj[a].append(i);un[a].add(b);un[b].add(a)
   rem=set(un);parts=[]
   while rem:
    r=rem.pop();q=[r];C={r}
    for a in q:
     for b in un[a]:
      if b in rem:rem.remove(b);C.add(b);q.append(b)
    parts.append(C)
   print('balanced!',len(parts),'parts',len(frozen),'frozen',flush=True)
   if len(parts)==1:
    stack=[(next(iter(adj)),None)];w=[]
    while stack:
     a,c=stack[-1]
     if adj[a]:
      i=adj[a].pop();_,b,_,c=E[i-1];stack.append((b,c))
     else:
      stack.pop()
      if c is not None:w.append(c)
    w=w[::-1]
    assert len(w)==k**n
    ww=w+w[:n-1];assert len({tuple(ww[i:i+n])for i in range(L)})==L
    cnt=[0]*k;lo=[[0]*k for _ in range(k)];hi=[[0]*k for _ in range(k)]
    for c in w:
     cnt[c]+=1
     for a in range(k):
      for b in range(k):
       d=cnt[a]-cnt[b];lo[a][b]=min(lo[a][b],d);hi[a][b]=max(hi[a][b],d)
    assert max(hi[a][b]-lo[a][b] for a in range(k) for b in range(k))<=n
    json.dump(w,open(f'dbflow-{n}-{k}-word.json','w'));print('WITNESS!',time.perf_counter()-st,flush=True);break
   for C in parts:
    if 0 in C:continue
    internal=[];exit=[]
    for a in C:
     for i in outs[a]:
      if E[i-1][1] in C:internal.append(i)
      else:exit.append(i)
    for i in internal:S.add_clause([-i]+exit)
  print('it',it,'status',ok,'frozen',len(frozen),'conflicts',S.accum_stats()['conflicts'],'sec',round(time.perf_counter()-st,3),flush=True)
  if time.perf_counter()-st>160: break
