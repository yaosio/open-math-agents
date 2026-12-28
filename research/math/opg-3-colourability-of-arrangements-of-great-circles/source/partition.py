"""Exact two-coordinate edge partition with face cuts and component contraction.
SAT failures at a fixed partition are not failures of the full arrangement.
"""
from midpoint import *

def component(n,E,equal):
 adj=[[] for _ in range(n)]
 for i,(u,v,s) in enumerate(E):
  if equal(i):adj[u].append((v,s,i));adj[v].append((u,s,i))
 root=[-1]*n;phase=[0]*n;pred=[None]*n;bad=set();roots=[]
 for v in range(n):
  if root[v]>=0:continue
  root[v]=len(roots);roots.append(v);Q=[v]
  for u in Q:
   for w,s,i in adj[u]:
    q=phase[u]^s
    if root[w]<0:root[w]=root[u];phase[w]=q;pred[w]=(u,i);Q.append(w)
    elif phase[w]!=q:bad.add(root[u])
 return root,phase,pred,bad,len(roots)
def trace(pred,u,v):
 a={u:[]};p=[]
 while pred[u] is not None:
  u,e=pred[u];p=p+[e];a[u]=p
 q=[]
 while v not in a:
  v,e=pred[v];q.append(e)
 return a[v]+q

def quotient(n,E,H,signed):
 # H is midpoint-changing. For h, T edges contract. For t, H edges contract.
 G=[(u,v,s if signed else 0) for u,v,s in E]
 eq=lambda i: bool(H[i])==signed
 rt,phase,pred,bad,m=component(n,G,eq);constraints=set()
 for i,(u,v,s) in enumerate(G):
  if eq(i):continue
  r,q=rt[u],rt[v];p=phase[u]^phase[v]^s
  if r==q and p==0:
   path=trace(pred,u,v)
   assert path
   cut=[i]+path
   return None,cut,m
  constraints.add((min(r,q),max(r,q),p))
 def v(i,c):return 3*i+c+1
 C=[]
 for i in range(m):C.append([v(i,c) for c in range(3)]);C.extend([-v(i,a),-v(i,b)] for a,b in I.combinations(range(3),2))
 for i in bad:C.append([v(i,0)])
 for r,q,s in constraints:
  for c in range(3):C.append([-v(r,c),-v(q,(-c if s else c)%3)])
 with Solver(name='cadical195',bootstrap_with=C) as slv:
  ans=slv.solve();model=set(slv.get_model()) if ans else None
 if not ans:return None,None,m
 c=[next(c for c in range(3) if v(i,c) in model) for i in range(m)]
 out=[(-c[rt[i]] if phase[i] else c[rt[i]])%3 for i in range(n)]
 return out,None,m

def solve_partition(z,iterations=10000):
 start=time.perf_counter();P,E,A,F=swept_faces(z);n=len(P);m=len(E);C=[];seen=set()
 for es in F.values():
  e=tuple(sorted(i//2+1 for i in es))
  if e in seen:continue
  seen.add(e)
  for j in e:
   C.append([-j]+[i for i in e if i!=j]);C.append([j]+[-i for i in e if i!=j])
 c0=len(C);ncut=0;nf=0
 with Solver(name='cadical195',bootstrap_with=C) as slv:
  slv.set_phases([-i for i in range(1,m+1)])
  for it in range(1,iterations+1):
   if not slv.solve():return {'answer':False,'iterations':it,'cuts':ncut,'full_blocks':nf,'seconds':time.perf_counter()-start}
   model=set(slv.get_model());H=[i in model for i in range(1,m+1)]
   h,cut,mh=quotient(n,E,H,False)
   if h is not None:t,cut,mt=quotient(n,E,H,True)
   else:t=None;mt=None
   if h is not None and t is not None:
    assert compatible(h,t,E);c=unht(h,t);assert all(c[2*u+b]!=c[2*v+(b^s)] for u,v,s in E for b in (0,1))
    return {'answer':True,'iterations':it,'cuts':ncut,'full_blocks':nf,'H_count':sum(H),'edge_count':m,'quotient_sizes':[mh,mt],'seconds':time.perf_counter()-start,'coloring':c}
   if cut is not None:ncut+=1;slv.add_clause([-i-1 if H[i] else i+1 for i in cut])
   else:nf+=1;slv.add_clause([-i-1 if H[i] else i+1 for i in range(m)])
 return {'answer':None,'iterations':iterations,'cuts':ncut,'full_blocks':nf,'seconds':time.perf_counter()-start}
if __name__=='__main__':
 for f in sys.argv[1:]:
  z=json.load(open(f))['integer_normals'];r=solve_partition(z);print(f,{k:v for k,v in r.items() if k!='coloring'},flush=True)
