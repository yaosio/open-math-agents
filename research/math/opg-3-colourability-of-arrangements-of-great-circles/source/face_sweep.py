"""Exact face labels from one sign vector per carrier, updated by single flips."""
from dual_flow import *

def swept_faces(z):
 P,E=ordered_graph(z);n=len(z);p=[cross(z[i],z[j]) for i,j in P];m=len(E)*2
 by=[defaultdict(list) for _ in z];arcs=[None]*m;faces=defaultdict(list)
 def point(u):
  x=p[u//2];return tuple(-a for a in x) if u&1 else x
 for j,(u,v,s) in enumerate(E):
  i=next(iter(set(P[u])&set(P[v])))
  for t in (0,1):
   a,b=2*u+t,2*v+(t^s);e=2*j+t
   by[i][a].append((b,e));by[i][b].append((a,e))
 for i,adj in enumerate(by):
  u=start=next(iter(adj));v,e=adj[u][0];a,b=point(u),point(v)
  base=0
  for l,zl in enumerate(z):
   if l==i:continue
   x,y=dot(zl,a),dot(zl,b);assert x or y;assert x*y>=0
   if (x or y)>0:base|=1<<l
  initial=base;seen=set()
  while e not in seen:
   seen.add(e);f0=base;f1=base|(1<<i);faces[f0].append(e);faces[f1].append(e)
   positiveleft=dot(cross(point(u),point(v)),z[i])>0;blackpositive=f1.bit_count()%2==0
   arcs[e]=(u,v) if positiveleft==blackpositive else (v,u)
   l=next(j for j in P[v//2] if j!=i);base^=1<<l
   ((w,k),)=((w,k) for w,k in adj[v] if k!=e)
   u,v,e=v,w,k
  assert u==start and len(seen)==2*(n-1) and base==initial
 assert len(faces)==2*len(P)+2
 return P,E,arcs,faces

if __name__=='__main__':
 rng=random.Random(49851)
 for k in (10,20,40,80,160,320):
  z=gen(k,rng)
  t=time.perf_counter();P,E,a,F=face_data(z);s=time.perf_counter()-t
  t=time.perf_counter();Q,H,b,G=swept_faces(z);r=time.perf_counter()-t
  assert P==Q and E==H and a==b and {x:sorted(y) for x,y in F.items()}=={x:sorted(y) for x,y in G.items()}
  print(k,len(F),f'{s:.6f}s',f'{r:.6f}s',f'{s/r:.2f}x',flush=True)
