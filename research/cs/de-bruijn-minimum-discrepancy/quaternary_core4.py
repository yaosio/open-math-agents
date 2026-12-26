"""Search only a small neighborhood of the pure ICR orbit, then attach whole
other orbits by discrepancy-preserving swaps with allowed constant depths.
No claim of a general construction until the attachment argument is proved."""
import sys,itertools,random,time,json
from collections import defaultdict
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
def attempt(n,layers,budget=30000,tries=200):
 k=4;L=k**n;m=k**(n-1)
 W=list(itertools.product(range(k),repeat=n))
 F=lambda s:(s%m)*k+(s//m+1)%k
 I=lambda s:s//m
 allowed=[{d for d in range(k) if not(len(set(s))==1 and d==s[0]) and not(set(s)|{d}<={0,1}) and not(set(s)|{d}<={1,2})} for s in W]
 O=[];oid=[-1]*L;R=set(range(L))
 while R:
  a=min(R);s=a;q=[]
  while s in R:R.remove(s);oid[s]=len(O);q.append(s);s=F(s)
  O.append(q)
 A=[set.intersection(*(allowed[s] for s in q))for q in O]
 rel=[set()for q in O]
 for s in range(L):
  for b in range(k):rel[oid[s]].add(oid[b*m+s%m])
 core={oid[i]for i in (0,4,8,12)}
 for _ in range(layers):core|=set.union(*(rel[i]for i in core))
 Q=sorted(s for i in core for s in O[i]);QS=set(Q)
 print('core',n,layers,'orbits',len(core),'of',len(O),'states',len(Q),flush=True)
 pool=IDPool();cl=[];dvar={s:{d:pool.id()for d in allowed[s]}for s in Q}
 for ds in dvar.values():cl+=CardEnc.equals(list(ds.values()),1,vpool=pool,encoding=EncType.seqcounter).clauses
 out={s:[]for s in Q};inc={s:[]for s in Q};arcs={}
 for s in Q:
  b=I(s);normal=(b+1)%k
  for c in range(k):
   t=(s%m)*k+c
   if t not in QS:continue
   opts=[(d,d)for d in allowed[s]&allowed[t]] if c==normal else [(c,normal)] if c in allowed[s] and normal in allowed[t] else []
   if not opts:continue
   z=pool.id();arcs[z]=(s,t);out[s].append(z);inc[t].append(z)
   cl.append([-z]+[dvar[s][d]for d,dt in opts])
   for d,dt in opts:cl.append([-z,-dvar[s][d],dvar[t][dt]])
 for x in list(out.values())+list(inc.values()):cl+=CardEnc.equals(x,1,vpool=pool,encoding=EncType.seqcounter).clauses
 st=time.perf_counter()
 r=random.Random(17)
 with Solver(name='cadical195',bootstrap_with=cl)as S:
  for it in range(100):
   S.conf_budget(budget);ok=S.solve_limited()
   if ok is not True:print('core result',ok,'sec',time.perf_counter()-st,flush=True);return
   M=set(S.get_model());pp={arcs[z][0]:arcs[z][1]for z in arcs if z in M}
   rem=set(Q);parts=[]
   while rem:
    s=min(rem);q=[s];rem.remove(s);t=pp[s]
    while t!=s:q.append(t);rem.remove(t);t=pp[t]
    parts.append(q)
   if len(parts)!=1:
    for C in parts:
     S0=set(C);cross=[z for s in C for z in out[s]if arcs[z][1]not in S0]
     if not cross:return
     S.add_clause(cross)
    continue
   dep={s:next(d for d,z in dvar[s].items()if z in M)for s in Q}
   best=0
   # Greedy attach one whole outside orbit per switch. Eligible free
   # orbit choices are randomized, prioritize constrained leaves.
   for tr in range(tries):
    pp2=dict(pp);d=dict(dep);grown=set(core);front=list(Q);r.shuffle(front)
    while True:
     choices=[]
     for u in front:
      if pp2[u]!=F(u):continue
      b=(d[u]-1)%k;v=b*m+u%m;o=oid[v]
      if o in grown:continue
      dnew=(I(u)+1)%k
      if dnew not in A[o]:continue
      choices.append((len(A[o]),r.random(),u,v,o,dnew))
     if not choices:break
     _,_,u,v,o,dnew=min(choices)
     grown.add(o)
     for s in O[o]:pp2[s]=F(s);d[s]=dnew;front.append(s)
     pp2[u],pp2[v]=pp2[v],pp2[u]
    best=max(best,len(grown))
    if len(grown)==len(O):
     s=0;word=[];seen=set()
     while s not in seen:seen.add(s);word.append(I(s));s=pp2[s]
     assert len(seen)==L and s==0
     c=[0]*k;lo=[[0]*k for _ in range(k)];hi=[[0]*k for _ in range(k)]
     for a in word:
      c[a]+=1
      for a in range(k):
       for b in range(k):
        x=c[a]-c[b];lo[a][b]=min(lo[a][b],x);hi[a][b]=max(hi[a][b],x)
     assert max(hi[a][b]-lo[a][b]for a in range(k)for b in range(k))<=n
     print('FOUND',n,'core',len(core),'joins',len(O)-len(core),'try',tr,'sec',round(time.perf_counter()-st,3),flush=True)
     json.dump({'word':word,'core':Q,'core_next':pp,'core_depth':dep},open(f'quaternary-core4-{n}.json','w'))
     return True
   print('core cycle',it,'greedy best',best,'of',len(O),'forced',sum(len(a)==1 for a in A),flush=True)
   # Different small core solution, not enumerate entire word space.
   S.add_clause([-z for z,(s,t)in arcs.items()if pp[s]==t])
   if time.perf_counter()-st>90:return
for n in map(int,sys.argv[1:] or ['4','5','6','7']):
 for l in (0,):
  if attempt(n,l,15000,100):break
