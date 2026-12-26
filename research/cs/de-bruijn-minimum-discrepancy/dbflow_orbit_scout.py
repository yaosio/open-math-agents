"""Exhaust all orientations of the 5 nonanchor pair bounds up to relabeling.
Compare all cyclic increment orders for their compatible ICR orbit coverage.
This is a small structural census, not a search over de Bruijn sequences.
"""
import itertools,numpy as np,time,json
from dbbox_general import graph
n=3;k=6;m=k-1
pairs=list(itertools.combinations(range(m),2))
perm=list(itertools.permutations(range(m)))
reps=[];seen=set()
for bits in range(1<<len(pairs)):
 if bits in seen:continue
 T=np.zeros((m,m),dtype=np.int8)
 for j,(a,b) in enumerate(pairs):T[a,b]=1+((bits>>j)&1);T[b,a]=3-T[a,b]
 for p in perm:
  code=sum((int(T[p[a],p[b]])-1)<<j for j,(a,b) in enumerate(pairs));seen.add(code)
 reps.append((bits,T))
print('tournament classes',len(reps),flush=True)
best=(-1,None);st=time.perf_counter()
for bits,T in reps:
 V,E=graph(k,n,T);lab=[[] for _ in range(k**n)];out=[{}for _ in V]
 for i,(a,b,l,c) in enumerate(E):lab[l].append(i);out[a][l]=i
 local=0
 for p in itertools.permutations(range(1,k)):
  arr=(0,)+p;nx={a:b for a,b in zip(arr,arr[1:]+arr[:1])}
  F=lambda s:s%(k**(n-1))*k+nx[s//(k**(n-1))]
  rem=set(range(k**n));orbits=[]
  while rem:
   x=min(rem);q=[x];rem.remove(x);y=F(x)
   while y!=x:q.append(y);rem.remove(y);y=F(y)
   orbits.append(q)
  good=0;cnt=0;es=[]
  for orb in orbits:
   c=0
   for i in lab[orb[0]]:
    a,b,l,t=E[i];v=b
    for l in orb[1:]:
     j=out[v].get(l)
     if j is None:break
     v=E[j][1]
    else:
     if v==a:c+=1
   if c:good+=len(orb);cnt+=1
   es.append(c)
  local=max(local,good)
  if good>best[0] or (good==best[0] and len(E)<best[2]):
   best=(good,(bits,arr,es),len(E))
   print('new best compatible labels',best,'graph',len(V),len(E),'elapsed',round(time.perf_counter()-st,3),flush=True)
   with open('dbflow-orbit-scout-best.json','w')as f:json.dump({'T':T.tolist(),'perm':arr,'embeddings':es,'labels':good},f)
 print('class',bits,'best',local,'V/E',len(V),len(E),flush=True)
print('done',round(time.perf_counter()-st,3),flush=True)
