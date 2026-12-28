from signed_colour import *
def quotient_sat(P,E,budget=None,triangle=False):
 t=time.perf_counter();n=len(P);clauses=[]
 def c(i,k):return 5*i+k+1
 def x(i):return 5*i+4
 def b(i):return 5*i+5
 for i in range(n):
  clauses.append([c(i,k) for k in range(3)])
  clauses.extend([-c(i,k),-c(i,l)] for k,l in I.combinations(range(3),2))
  clauses.append([-x(i),-b(i)])
 for i,j,s in E:
  for k,l in I.product(range(3),repeat=2):
   cond=[-c(i,k),-c(j,l)]
   if k==l:clauses.append(cond+[-x(i),-x(j)])
   else:clauses.extend([cond+[-x(i),x(j)],cond+[x(i),-x(j)]])
   flip=bool(s)^(k==l)
   cond += [x(i),x(j)]
   if flip: clauses.extend([cond+[b(i),b(j)],cond+[-b(i),-b(j)]])
   else: clauses.extend([cond+[b(i),-b(j)],cond+[-b(i),b(j)]])
 if triangle:
  adj=[{} for i in P]
  for i,j,s in E:adj[i][j]=s;adj[j][i]=s
  for i in range(n):
   for j in adj[i]:
    if j<=i:continue
    for l in adj[i].keys()&adj[j].keys():
     if l<=j:continue
     s=adj[i][j]^adj[j][l]^adj[i][l]
     cond=[x(i),x(j),x(l)]
     if not s:
      for u,v in [(i,j),(j,l),(i,l)]:
       for k in range(3):clauses.append(cond+[-c(u,k),-c(v,k)])
     else:
      for a,d,e in I.permutations(range(3)):clauses.append(cond+[-c(i,a),-c(j,d),-c(l,e)])
 # Global color cyclic symmetry
 clauses.append([c(0,0)])
 with Solver(name='cadical195',bootstrap_with=clauses) as slv:
  if budget is not None:slv.conf_budget(budget);ans=slv.solve_limited()
  else:ans=slv.solve()
  model=set(slv.get_model()) if ans else None;stats=slv.accum_stats()
 full=None
 if model:
  full=[]
  for i in range(n):
   k=next(k for k in range(3) if c(i,k) in model)
   if x(i) in model:full.extend([k,k])
   else:
    bit=b(i) in model;full.extend([(k+1+bit)%3,(k+2-bit)%3])
  assert all(full[2*i+a]!=full[2*j+(a^s)] for i,j,s in E for a in (0,1))
 return {'answer':ans,'vars':5*n,'clauses':len(clauses),'seconds':time.perf_counter()-t,'stats':stats,'coloring':full}
if __name__=='__main__':
 z=json.load(open(sys.argv[1]))['integer_normals'];P,E=signed_graph(z)
 for x in [False,True]:
  r=quotient_sat(P,E,budget=100000,triangle=x);print(x,{k:v for k,v in r.items() if k!='coloring'},flush=True)
