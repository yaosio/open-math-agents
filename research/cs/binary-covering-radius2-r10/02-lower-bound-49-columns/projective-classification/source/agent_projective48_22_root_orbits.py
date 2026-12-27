#!/usr/bin/env python3
"""Reduce direct capacity candidates under block GL2 and swap, with chosen root."""
import itertools,json,pathlib,time,collections
root=pathlib.Path(__file__).parent
exec(compile((root/'agent_projective48_orbits.py').read_text().split('P=sorted')[0],str(root/'agent_projective48_orbits.py'),'exec'))
F=json.load(open(root/'agent-projective48-22-orbits.json'))['orbits']
T=set()
for row in (root/'agent-projective48-22-candidates.txt').read_text().splitlines():
 r=list(map(int,row.split()));assert r[0]==len(r)-1
 S=tuple(sorted(itertools.chain.from_iterable(F[i] for i in r[1:])))
 assert len(S)==16;T.add(S)
assert len(T)==2700
def mapv(v,k):
 a=[(v>>(2*i))&3 for i in range(4)]
 if k==0:a[0],a[1]=a[1],a[0]
 elif k==1:a[0]=mul(a[0],2)
 elif k==2:a[0]^=a[1]
 elif k==3:a[2],a[3]=a[3],a[2]
 elif k==4:a[2]=mul(a[2],2)
 elif k==5:a[2]^=a[3]
 elif k==6:a=a[2:]+a[:2]
 elif k==7:a=[mul(x,x) for x in a]
 return rep(sum(x<<(2*i) for i,x in enumerate(a)))
P=sorted({rep(v) for v in range(1,256)})
G=[{x:mapv(x,k) for x in P} for k in range(8)]
# All these preserve the invariant family: commute or normalize the diagonal.
# BFS on support with a marked projective point, then rescale actual root to canonical rep.
R={(S,r) for S in T for r in S};out=[];hist=collections.Counter();start=time.monotonic()
while R:
 p=min(R);R.remove(p);Q=[p]
 for S,r in Q:
  for g in G:
   Sq=tuple(sorted(g[x] for x in S));rq=g[r]
   assert Sq in T
   q=(Sq,rq)
   if q in R:R.remove(q);Q.append(q)
 S,r=p
 V=sorted({scale(x,a)^r for x in S for a in (1,2,3)})
 assert len(V)==48 and 0 in V and len({x^y for x,y in itertools.combinations(V,2)})==255
 m=collections.Counter(x^y for x,y in itertools.combinations(V,2));assert min(m.values())>=4
 out.append({'projective':S,'root':r,'projection':[0,0]+V,'orbitSize':len(Q)})
 hist[len(Q)]+=1
print('root classes',len(out),'sizes',hist,'seconds',time.monotonic()-start,flush=True)
json.dump(out,open(root/'agent-projective48-22-root-classes.json','w'),indent=2)
