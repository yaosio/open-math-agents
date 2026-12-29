"""Embed each exact abstract obstruction in ternary five-dimensional Hamming graph."""
from projected_ball_prune import *
import json
A=[sum(1<<j for j in N[i]) for i in range(243)]
B2=[sum(1<<j for j in range(243) if i!=j and sum(a!=b for a,b in zip(F[i],F[j]))<=2) for i in range(243)]
ALL=(1<<243)-1
T=[[ix[tuple((a+b)%3 for a,b in zip(w,t))] for w in F] for t in F]
known=set();allnew=set();reps=[]
for r,l in enumerate(open('/tmp/a373-projected-abstract-atlas.txt')):
 k,*d=map(int,l.split());E=list(combinations(range(k),2));R=[[0]*k for i in range(k)]
 for (i,j),x in zip(E,d):R[i][j]=R[j][i]=x
 # degree 5 demand-2 star is already excluded by the selected-center packing constraint.
 if any(row.count(2)>=5 for row in R):print(r,'star-covered',flush=True);continue
 start=max(range(k),key=lambda i:(R[i].count(2),sum(R[i])))
 t=time.monotonic();sol=set();nodes=0
 def dfs(assign,avail,used):
  global nodes
  nodes+=1
  if len(assign)==k:
   sol.add(tuple(sorted(assign.values())));return
  rem=[i for i in range(k) if i not in assign];j=min(rem,key=lambda j:(avail[j].bit_count(),-sum(R[j])))
  q=avail[j]&~used
  while q:
   b=q&-q;q-=b;x=b.bit_length()-1;D=avail[:]
   for i in rem:
    if i==j:continue
    if R[i][j]==2:D[i]&=A[x]
    elif R[i][j]==1:D[i]&=B2[x]
    D[i]&=~b
    if not D[i]:break
   else:dfs({**assign,j:x},D,used|b)
 V=[ALL]*k
 for i in range(k):
  if R[i][start]==2:V[i]=A[0]
  elif R[i][start]==1:V[i]=B2[0]
 dfs({start:0},V,1)
 out=set()
 for q in sol:
  # Exclude any pattern already violating projected degree max4.
  if any(sum(x in N[y] for x in q)>=5 for y in q):continue
  for t0 in T:out.add(tuple(sorted(t0[x] for x in q)))
 print(r,'demand',d,'roots',len(sol),'placements',len(out),'nodes',nodes,'seconds',time.monotonic()-t,flush=True)
 allnew|=out;reps.append(dict(type=r,demands=d,rooted=len(sol),placements=len(out),representative=min(out) if out else None))
json.dump(sorted(allnew),open('/tmp/a373-projected-abstract-atlas-cuts.json','w'));json.dump(reps,open('/tmp/a373-projected-abstract-atlas-manifest.json','w'),indent=2)
print('total distinct',len(allnew),flush=True)
