"""Compress balance-flow search by locking compatible incremented-register
orbits as units; leave only incompatible and selected additional orbits open.
A full assignment with all labels and connected flow is checked independently.
"""
from pathlib import Path
import sys,time,json
from collections import defaultdict
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
inp=sys.argv[1]; n,k=map(int,inp.split('-')[1:3])
with open(inp) as f:
 V,M,L=map(int,f.readline().split());E=[tuple(map(int,l.split())) for l in f]
lab=[[] for _ in range(L)]; out=[{} for _ in range(V)]
ins=[[] for _ in range(V)];outs=[[] for _ in range(V)]
for i,(a,b,l,c) in enumerate(E,1):
 lab[l].append(i);out[a][l]=i;outs[a].append(i);ins[b].append(i)
# base ICR: shift then append head+1
arr=tuple(json.load(open("dbflow-orbit-scout-best.json"))["perm"]);nx={a:b for a,b in zip(arr,arr[1:]+arr[:1])}
F=lambda s:s%(k**(n-1))*k+nx[s//(k**(n-1))]
rem=set(range(L));orbits=[]
while rem:
 x=min(rem);q=[x];rem.remove(x);y=F(x)
 while y!=x:q.append(y);rem.remove(y);y=F(y)
 orbits.append(q)
choices=[]
for orb in orbits:
 pairs=[]
 for i in lab[orb[0]]:
  a,b,l,c=E[i-1];p=[i];v=b
  for l in orb[1:]:
   j=out[v].get(l)
   if j is None:break
   p.append(j);v=E[j-1][1]
  if len(p)==len(orb) and v==a:pairs.append(p)
 choices.append(pairs)
print('orbits',len(orbits),'lengths',[len(o) for o in orbits],'embeddings',[len(q) for q in choices],flush=True)
# Determine if union of all admissible embeddings is connected. Distinct orbit pairs
# may potentially meet and be joined without changing any label.
meets=[set()for _ in orbits];vis=defaultdict(set)
for i,C in enumerate(choices):
 for p in C:
  for j in p:a,b,l,c=E[j-1];vis[a].add(i);vis[b].add(i)
for S in vis.values():
 for i in S:meets[i]|=S-{i}
for i,S in enumerate(meets):print(i,'degree',len(S),'neighbors',sorted(S),flush=True)
# SAT: exact one arc per label, node balance. Gate lock on each compatible orbit
# so lock forces all chosen edges to form one ICR embedding. Unlocked choices unrestricted.
pool=IDPool(start_from=M+1);cnf=[]
for x in lab:cnf+=CardEnc.equals(x,1,vpool=pool,encoding=EncType.seqcounter).clauses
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
 AA=total(a,kk+1);BB=total(b,kk+1)
 for x,y in zip(AA[:kk],BB[:kk]):cnf.extend([[-x,y],[-y,x]])
 if len(AA)>kk:cnf.append([-AA[kk]])
 if len(BB)>kk:cnf.append([-BB[kk]])
locks={}
for i,C in enumerate(choices):
 if not C:continue
 gate=pool.id();locks[gate]=i
 # embedding choices have distinct first arcs, no extra vars necessary
 cnf.append([-gate]+[p[0] for p in C])
 for p in C:
  for j in p[1:]:cnf.append([-gate,-p[0],j])
frozen=set(locks)
# Pure core and isolated compatible orbits must be changed if no other possible orbit can meet.
# keep even isolated locks: unlocked orbit arcs can connect them
print('initial locks',len(frozen),'unlocked',[i for i in range(len(orbits)) if i not in {locks[x] for x in frozen}],flush=True)
st=time.perf_counter()
with Solver(name='cadical195',bootstrap_with=cnf) as S:
 for it in range(80):
  S.conf_budget(12000);ok=S.solve_limited(assumptions=list(frozen))
  if ok is False:
   core=S.get_core()
   if not core:print('UNSAT full box');break
   # Release one orbit whose unlocking frees the fewest labels but touches many neighbors.
   gate=max(core,key=lambda x:(len(meets[locks[x]])/len(orbits[locks[x]]),len(choices[locks[x]])))
   frozen.discard(gate)
  elif ok is None:
   if frozen:
    gate=max(frozen,key=lambda x:len(meets[locks[x]])/len(orbits[locks[x]]));frozen.remove(gate)
   else:break
  else:
   m=set(S.get_model());selected=[j for j in range(1,M+1) if j in m]
   adj=defaultdict(list);und=defaultdict(set)
   for j in selected:a,b,l,c=E[j-1];adj[a].append((b,c));und[a].add(b);und[b].add(a)
   rem=set(und);parts=[]
   while rem:
    a=rem.pop();q=[a];P={a}
    for v in q:
     for w in und[v]:
      if w in rem:rem.remove(w);P.add(w);q.append(w)
    parts.append(P)
   print('balanced parts',len(parts),'locks',len(frozen),flush=True)
   if len(parts)==1:
    stack=[(next(iter(adj)),None)];w=[]
    while stack:
     v,c=stack[-1]
     if adj[v]:stack.append(adj[v].pop())
     else:
      stack.pop()
      if c is not None:w.append(c)
    w=w[::-1];ww=w+w[:n-1];assert len(w)==L and len({tuple(ww[i:i+n])for i in range(L)})==L
    counts=[0]*k;lo=[[0]*k for _ in range(k)];hi=[[0]*k for _ in range(k)]
    for c in w:
     counts[c]+=1
     for a in range(k):
      for b in range(k):
       d=counts[a]-counts[b];lo[a][b]=min(lo[a][b],d);hi[a][b]=max(hi[a][b],d)
    assert max(hi[a][b]-lo[a][b] for a in range(k) for b in range(k))<=n
    json.dump(w,open(f'dbflow-{n}-{k}-orbit-word.json','w'));print('FOUND!',time.perf_counter()-st,flush=True);break
   for P in parts:
    if 0 in P:continue
    internal=[];exit=[]
    for a in P:
     for j in outs[a]:
      if E[j-1][1] in P:internal.append(j)
      else:exit.append(j)
    for j in internal:S.add_clause([-j]+exit)
  print('it',it,'status',ok,'locks',len(frozen),'conflicts',S.accum_stats()['conflicts'],'sec',round(time.perf_counter()-st,3),flush=True)
  if time.perf_counter()-st>150:break
