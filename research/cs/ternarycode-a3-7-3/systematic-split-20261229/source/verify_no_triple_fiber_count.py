"""Independent simple Python clique enumeration of each 4D no-triple block."""
from itertools import product
import json,time
F=list(product(range(3),repeat=4));E=[[sum(a!=b for a,b in zip(x,y)) for y in F] for x in F];A=[{j for j,d in enumerate(row) if d>=3} for row in E];ref=json.load(open('/tmp/a373-no-triple-fiber-count.json'))['polynomials']
for w in range(4):
 t=time.monotonic();hist=[0]*7;P=[i for i in range(81) if min(E[i][0],E[i][39])+w>=3]
 def dfs(Q,V):
  hist[len(Q)]+=1
  if len(Q)==6:return
  for j,x in enumerate(V):
   if any(sum(F[y][c]==F[x][c] for y in Q)>=2 for c in range(4)):continue
   dfs(Q+[x],[y for y in V[j+1:] if y in A[x]])
 dfs([0,39] if w==0 else [],P)
 assert hist==ref[str(w)],(w,hist)
 print(w,hist,'sec',time.monotonic()-t,flush=True)
