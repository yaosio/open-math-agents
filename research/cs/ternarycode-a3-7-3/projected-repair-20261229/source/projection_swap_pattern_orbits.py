"""Exact symmetry quotient of capacity-surviving projected swap patterns."""
from projected_ball_prune import *
from projection_coordinate_orbits import reps
def project_group(W,gs,coords):
 perm,_=reps(W,gs);rem=[i for i in range(7) if i not in coords];P=[]
 for g,c in zip(gs,perm):
  if {c[i] for i in rem}!=set(rem):continue
  m=[{w[i]:W[g[k]][c[i]] for k,w in enumerate(W)} for i in range(7)]
  p=[]
  for w in F:
   y=[None]*5
   for k,i in enumerate(rem):
    y[rem.index(c[i])]=m[i][w[k]]
   p.append(ix[tuple(y)])
  assert len(set(p))==243;P.append(p)
 return P
def get(name,coords):
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
  W=[tuple(map(int,l)) for l in tar.extractfile(name+'.txt').read().decode().splitlines() if len(l)==7]
  gs=[list(map(int,l.split())) for l in tar.extractfile(name+'.sym').read().decode().splitlines()[1:]]
 P={ix[tuple(w[i] for i in range(7) if i not in coords)] for w in W};count,allowed,h=prune(P);G=project_group(W,gs,coords)
 assert all({g[i] for i in P}==P for g in G)
 patterns=set()
 for x,y in combinations(sorted(set(range(243))-P),2):
  for d in allowed.get((x,y),P):patterns.add((d,x,y))
 assert len(patterns)==count
 orbit=[]
 while patterns:
  d,x,y=min(patterns);s={(g[d],*sorted([g[x],g[y]])) for g in G};assert s<=patterns
  patterns-=s;orbit.append((d,x,y,len(s)))
 assert sum(r[3] for r in orbit)==count
 return P,orbit,len(G),count
if __name__=='__main__':
 import sys,json
 name=sys.argv[1];coords=tuple(map(int,sys.argv[2]));P,o,g,c=get(name,coords)
 print(name,coords,'stabilizer',g,'patterns',c,'orbits',len(o),flush=True)
 json.dump(dict(seed=name,coords=coords,P=sorted(P),orbits=o),open(f'/tmp/a373-{name}-{sys.argv[2]}-swap-orbits.json','w'))
