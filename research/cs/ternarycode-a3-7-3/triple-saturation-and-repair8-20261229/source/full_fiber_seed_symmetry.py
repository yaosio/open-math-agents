"""Enumerate full projection-preserving Hamming isometries of the three 99 seeds.
Each is explicitly checked against literal code and yields tail/group maps for core lifting.
"""
from full_fiber_repair import *
from shell_augment_center_orbits import stats,profile
def autos(W):
 a=W[0];A=(W-a)%3;ca,ja=stats(A);T={tuple(w) for w in W};out=set()
 for t in W:
  B=(W-t)%3
  if profile(A)!=profile(B):continue
  cb,jb=stats(B);opts=[]
  for i in range(7):
   q=[]
   for j in (range(3) if i<3 else range(3,7)):
    for f in (1,2):
     if np.array_equal(ca[i],cb[j][[0,f,3-f]]):q.append((j,f))
   opts.append(q)
  if any(not q for q in opts):continue
  order=sorted(range(7),key=lambda i:len(opts[i]));assn={}
  def dfs(k,used):
   if k==7:
    X=np.zeros_like(W)
    for i,(j,f) in assn.items():X[:,j]=(A[:,i]*f+t[j])%3
    if {tuple(w) for w in X}==T:
     out.add(tuple((assn[i][0],assn[i][1],int((t[assn[i][0]]-a[i]*assn[i][1])%3)) for i in range(7)))
    return
   i=order[k]
   for j,f in opts[i]:
    if j in used:continue
    if any(not np.array_equal(ja[i,h],jb[j,l][np.ix_([0,f,3-f],[0,g,3-g])]) for h,(l,g) in assn.items()):continue
    assn[i]=(j,f);dfs(k+1,used|{j});del assn[i]
  dfs(0,set())
 return sorted(out)
if __name__=='__main__':
 for name,cc,W,blocks,grp in prepare():
  if len(sys.argv)>1 and sys.argv[1] not in name:continue
  t=time.monotonic();A=autos(W);T=list(product(range(3),repeat=4));ti={w:i for i,w in enumerate(T)};G={int(w[3:]@weights[3:]):int(g) for w,g in zip(W,grp)};GI={v:k for k,v in G.items()};maps=set()
  for a in A:
   Q=[]
   for y in T:
    z=[0]*4
    for i,(j,f,c) in enumerate(a[3:]):z[j-3]=(f*y[i]+c)%3
    Q.append(ti[tuple(z)])
   g=[G[Q[GI[i]]] for i in range(33)];maps.add((tuple(g),tuple(Q)))
  print(name,'full automorphisms',len(A),'distinct maps',len(maps),'seconds',time.monotonic()-t,flush=True);json.dump(dict(autos=A,maps=sorted(maps)),open(f'/tmp/a373-fiber-autos-{name}.json','w'))
