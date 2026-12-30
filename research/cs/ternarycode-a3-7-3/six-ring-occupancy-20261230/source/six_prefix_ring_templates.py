from itertools import product
P=list(product(range(3),repeat=3));D=lambda a,b:sum(x!=y for x,y in zip(a,b));N=[[j for j,q in enumerate(P) if D(p,q)==1] for p in P]
bad=set()
def dfs(path):
 if len(path)==6:
  if path[0] not in N[path[-1]]:return
  for i in range(6):
   gaps={path[i],path[(i+2)%6]}
   bad.add((tuple(sorted(gaps)),tuple(sorted(v for v in path if v not in gaps))))
  return
 for v in N[path[-1]]:
  if v not in path and all(D(P[v],P[j])<=2 for j in path):dfs(path+[v])
for i in range(27):dfs([i])
print('ring templates',len(bad))
for x,y in sorted(bad):print('bad',*x,*y)
