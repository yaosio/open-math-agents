"""Complete disconnected size-nine cases with a four-vertex component; list Pareto screen."""
from verify_connected_atlas import *
from itertools import combinations,permutations,product
from projected_connected_atlas import rows
graphs=[[(0,1),(1,2),(2,3)],[(0,1),(0,2),(0,3)],[(0,1),(1,2),(2,3),(3,0)],[(0,1),(0,2),(1,2),(0,3)]]
names=['path','star','square','paw'];bad={};t0=time.monotonic()
for r in json.load(open('/tmp/a373-connected-atlas-k4.json')):
 Q0=[int(np.array(x)@weights) for x in rows(r,4)];ed={e for e in combinations(range(4),2) if E[Q0[e[0]],Q0[e[1]]]==1}
 for name,G in zip(names,graphs):
  p=next((p for p in permutations(range(4)) if {tuple(sorted((p[a],p[b]))) for a,b in G}==ed),None)
  if p is not None:break
 Q=tuple(Q0[i] for i in p);V=collections.defaultdict(list)
 for x in range(243):
  d=[int(E[x,y]) for y in Q]
  if min(d)<2:continue
  m=sum(1<<i for i,a in enumerate(d) if a==2);V[m].append(x)
 minima=json.load(open('/tmp/a373-list-'+name+'-min.json'));G=sorted(V.items(),reverse=True);counts=[]
 def rec(i,n,v,r):
  if i==len(G):
   if n==5 and any(all(a>=b for a,b in zip(v,q)) for q in minima):counts.append(r)
   return
  m,U=G[i]
  for j in range(min(len(U),5-n)+1):rec(i+1,n+j,[v[i]+j*int(bool(m>>i&1)) for i in range(4)],r+[j])
 rec(0,0,[0]*4,[]);ct=im=star=0;t=time.monotonic()
 for cnt in counts:
  for p in product(*(combinations(U,n) for (m,U),n in zip(G,cnt))):
   O=sum(p,());S=Q+O;ct+=1
   if max(sum(N[x,y] for y in S) for x in S)>4:star+=1;continue
   if feasible(S):continue
   im+=1
   if all(feasible(S[:i]+S[i+1:]) for i in range(9)):bad[canonical(S)]=S
 print(name,'shape',[list(map(int,F[x])) for x in Q],'candidate',ct,'star',star,'infeasible',im,'sec',time.monotonic()-t,flush=True)
print('total minimal',len(bad),'time',time.monotonic()-t0)
json.dump([[list(map(int,F[x])) for x in q] for q in bad.values()],open('/tmp/a373-disconnected9-four-bad.json','w'),indent=2)
