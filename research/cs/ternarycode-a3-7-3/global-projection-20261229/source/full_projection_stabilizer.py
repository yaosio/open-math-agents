"""Complete automorphism group of projected set, including symmetries not lifting to the old code."""
from mixed_projection_isometry import *
from projected_ball_prune import prune
from projection_union_align import T
def group(P):
 ids=np.array(sorted(P));Q=F[ids];D=np.count_nonzero(Q[:,None]!=Q[None,:],axis=2);v=[tuple(np.bincount(row,minlength=6)) for row in D];f=collections.Counter(v);z=min(f,key=lambda a:(f[a],a));i=v.index(z);A=Q[i];a=((Q-A)%3)@weights;full=((F-A)%3)@weights;G=[]
 for j,B in enumerate(Q):
  if v[j]!=z:continue
  b=int(B@weights);out=np.sort(T[b,M[:,a]],axis=1);k=np.flatnonzero(np.all(out==ids,axis=1))
  for l in k:
   p=tuple(map(int,T[b,M[l,full]]));assert len(set(p))==243 and {p[x] for x in P}==set(P);G.append(p)
 assert len(set(G))==len(G)
 return G
if __name__=='__main__':
 import tarfile,sys
 name=sys.argv[1];coords=tuple(map(int,sys.argv[2]));start=time.monotonic()
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
  W=[tuple(map(int,l)) for l in tar.extractfile(name+'.txt').read().decode().splitlines() if len(l)==7]
 P={sum(w[j]*3**(4-k) for k,j in enumerate(j for j in range(7) if j not in coords)) for w in W};G=group(P)
 n,allowed,h=prune(P);patterns={(d,x,y) for x,y in itertools.combinations(sorted(set(range(243))-P),2) for d in allowed.get((x,y),P)}
 assert len(patterns)==n
 o=[]
 for d,x,y in sorted(patterns):
  if (d,x,y) not in patterns:continue
  s={(g[d],*sorted([g[x],g[y]])) for g in G};assert s<=patterns;patterns-=s;o.append((d,x,y,len(s)))
 assert sum(a[3] for a in o)==n
 print(name,coords,'full group',len(G),'patterns',n,'orbits',len(o),'sec',time.monotonic()-start,flush=True)
 json.dump(dict(seed=name,coords=coords,P=sorted(P),orbits=o,group=[list(x) for x in G]),open(f'/tmp/a373-{name}-{sys.argv[2]}-full-swap-orbits.json','w'))
