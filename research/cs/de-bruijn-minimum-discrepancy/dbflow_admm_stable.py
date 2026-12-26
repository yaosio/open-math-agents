"""Alternating exact projections: one arc per word vs integral balanced circulation.
Heuristic augmented-Lagrangian iteration; only a fully verified word is a result.
Each circulation subproblem is solved exactly by integral min-cost flow.
"""
import json,time,random,sys
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from collections import defaultdict
inp=sys.argv[1]; n,k=map(int,inp.split('-')[1:3])
with open(inp) as f:
 V,M,L=map(int,f.readline().split()); E=[tuple(map(int,l.split())) for l in f]
lab=[[] for _ in range(L)]
row=[];col=[];value=[]
for i,(a,b,l,c) in enumerate(E):
 lab[l].append(i)
 row.extend([a,b]);col.extend([i,i]);value.extend([1,-1])
A=coo_matrix((value,(row,col)),shape=(V,M)).tocsr()
r=random.Random(1731)
st=time.perf_counter(); best=10**9
y=np.zeros(M,dtype=np.int64)
seeds=sys.argv[2] if len(sys.argv)>2 else None
if seeds:
 score,*sel=map(int,Path(seeds).read_text().split()); y[sel]=1
else:
 for ids in lab:y[r.choice(ids)]=1
u=np.zeros(M,dtype=np.int64)
scale=100
for step in range(2000):
 # x-step exact minimum cost circulation. Small random tie breaks explore faces.
 weights=(1-2*y+2*u)*scale
 weights=weights+np.array([r.randrange(-5,6) for i in range(M)])
 res=linprog(weights,A_eq=A,b_eq=np.zeros(V),bounds=(0,1),method='highs-ds')
 assert res.success
 x=np.rint(res.x).astype(np.int64)
 assert np.max(np.abs(res.x-x))<1e-7 and not np.any(A@x)
 # label feasibility: L1 discrepancy of label counts
 counts=np.bincount([E[i][2] for i in np.flatnonzero(x)],minlength=L)
 score=np.abs(counts-1).sum()
 if score<best:
  best=int(score);print('best',step,best,'arc count',x.sum(),'sec',round(time.perf_counter()-st,3),flush=True)
  with open('dbflow-admm-stable-best.txt','w') as f:
   print(best,file=f);print(*np.flatnonzero(x),file=f)
 if score==0:
  sel=np.flatnonzero(x)
  adj=defaultdict(list);und=defaultdict(set)
  for i in sel:a,b,l,c=E[i];adj[a].append((b,c));und[a].add(b);und[b].add(a)
  S=set(und);root=next(iter(S));q=[root];S.remove(root)
  for v in q:
   for w in und[v]:
    if w in S:S.remove(w);q.append(w)
  if not S:
   w=[];stack=[(root,None)]
   while stack:
    v,c=stack[-1]
    if adj[v]:stack.append(adj[v].pop())
    else:
     stack.pop()
     if c is not None:w.append(c)
   w=w[::-1];ww=w+w[:n-1];assert len(w)==L and len({tuple(ww[i:i+n])for i in range(L)})==L
   counts=np.zeros((L+1,k),dtype=int)
   for i,c in enumerate(w):counts[i+1]=counts[i];counts[i+1,c]+=1
   d=counts[:,:,None]-counts[:,None,:];assert np.max(d.max(axis=0)-d.min(axis=0))<=n
   json.dump(w,open(f'dbflow-{n}-{k}-admm-word.json','w'));print('FOUND',step,time.perf_counter()-st,flush=True);break
  else:
   print('zero labels but disconnected',step,len(S),flush=True)
   # bias selected components away by randomly changing dual prices.
   for i in sel:u[i]+=r.choice([0,0,1])
 z=x+u
 ynew=np.zeros(M,dtype=np.int64)
 for ids in lab:
  m=max(z[i] for i in ids);cand=[j for j in ids if z[j]==m];old=next((j for j in cand if y[j]),None);ynew[old if old is not None else r.choice(cand)]=1
 u+=x-ynew;y=ynew
 if step%30==0:print('iter',step,'score',score,'best',best,'sec',round(time.perf_counter()-st,3),flush=True)
 if step and step%30==0:
  # bounded restart: preserve near solution, release multipliers.
  u=np.trunc(u/2).astype(np.int64)
 if time.perf_counter()-st>150:break
