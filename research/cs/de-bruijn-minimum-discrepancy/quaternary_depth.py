"""One-hot corrected histogram for k=4, high pair intervals {0,1},{1,2}.
All proper cyclic interval sums then lie in intervals of width n.
SAT pilot minimizes deviation from ICR after finding a valid cycle.
"""
import itertools,sys,time,json
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
def solve(n,budget):
 k=4;L=k**n;m=k**(n-1)
 W=list(itertools.product(range(k),repeat=n))
 allowed=[{d for d in range(k) if not(len(set(s))==1 and d==s[0]) and not(set(s)|{d}<={0,1}) and not(set(s)|{d}<={1,2})} for s in W]
 pool=IDPool();cl=[];dvar=[{d:pool.id() for d in ds} for ds in allowed]
 for ds in dvar:cl+=CardEnc.equals(list(ds.values()),1,vpool=pool,encoding=EncType.seqcounter).clauses
 out=[[]for _ in W];inc=[[]for _ in W];arcs={};changes=[]
 for s in range(L):
  b=s//m;normal=(b+1)%k
  for c in range(k):
   t=(s%m)*k+c
   opts=[(d,d)for d in allowed[s]&allowed[t]] if c==normal else [(c,normal)] if c in allowed[s] and normal in allowed[t] else []
   if not opts:continue
   z=pool.id();arcs[z]=(s,t,c);out[s].append(z);inc[t].append(z)
   if c!=normal:changes.append(z)
   cl.append([-z]+[dvar[s][d] for d,dt in opts])
   for d,dt in opts:cl.append([-z,-dvar[s][d],dvar[t][dt]])
 for x in out+inc:cl+=CardEnc.equals(x,1,vpool=pool,encoding=EncType.seqcounter).clauses
 print('encode',n,'states',L,'vars',pool.top,'clauses',len(cl),'non-normal',len(changes),flush=True)
 st=time.perf_counter();it=0;cuts=0
 with Solver(name='cadical195',bootstrap_with=cl) as S:
  while True:
   S.conf_budget(budget);ok=S.solve_limited()
   if ok is not True:print('result',n,ok,it,cuts,S.accum_stats()['conflicts'],'sec',time.perf_counter()-st,flush=True);return
   model=set(S.get_model());sel=[z for z in arcs if z in model]; nxt={arcs[z][0]:arcs[z][1]for z in sel}
   rem=set(range(L));parts=[]
   while rem:
    s=min(rem);q=[s];rem.remove(s);t=nxt[s]
    while t!=s:q.append(t);rem.remove(t);t=nxt[t]
    parts.append(q)
   if len(parts)==1:
    w=[s//m for s in parts[0]];ww=w+w[:n-1];assert len(set(tuple(ww[i:i+n])for i in range(L)))==L
    cnt=[0]*k;lo=[[0]*k for _ in range(k)];hi=[[0]*k for _ in range(k)]
    for c in w:
     cnt[c]+=1
     for a in range(k):
      for b in range(k):
       v=cnt[a]-cnt[b];lo[a][b]=min(lo[a][b],v);hi[a][b]=max(hi[a][b],v)
    assert max(hi[a][b]-lo[a][b]for a in range(k)for b in range(k))<=n
    switch=[(s,t,next(d for d,z in dvar[s].items() if z in model))for s,t in nxt.items()if t!=(s%m)*k+(s//m+1)%k]
    print('FOUND',n,'switches',len(switch),'iters',it,'conflicts',S.accum_stats()['conflicts'],'sec',round(time.perf_counter()-st,3),flush=True)
    json.dump({'word':w,'switches':switch,'depth':[next(d for d,z in ds.items()if z in model)for ds in dvar]},open(f'quaternary-depth-{n}.json','w'));return
   for q in parts:
    C=set(q);cross=[z for s in q for z in out[s] if arcs[z][1]not in C]
    if not cross:print('no outgoing',n,len(C));return
    S.add_clause(cross);cuts+=1
   it+=1
   if time.perf_counter()-st>90:print('timecap',n,it,cuts,flush=True);return
for n in map(int,sys.argv[1:] or ['3','4','5','6']):solve(n,40000)
