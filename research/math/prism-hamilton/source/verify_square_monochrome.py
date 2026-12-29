"""Independent direct checker for all monochrome square-smoothing cases.
No search for decompositions; replay four canonical local states and 48 matchings.
"""
import itertools as it,json,pathlib

def edges(long):
 if long:
  n=8;G=[(0,1),(1,2),(2,3),(3,0)]+[(i,i+4) for i in range(4)];P=[4,4,5,5,6,6,7,7]
 else:n=4;G=[(0,1),(2,3)];P=[0,0,1,1,2,2,3,3]
 E=[(u+z*n,v+z*n) for z in range(2) for u,v in G]+[(i,i+n) for i in range(n)]+[(a+z*n,2*n+8*z+i) for z in range(2) for i,a in enumerate(P)]
 return E,2*n

def signature(long,bits):
 E,k=edges(long);assert 0<=bits<1<<len(E);out=[]
 for c in (1,0):
  deg=[0]*(k+16);par=list(range(k+16))
  def root(x):
   while par[x]!=x:x=par[x]
   return x
  for j,(u,v) in enumerate(E):
   if bits>>j&1!=c:continue
   deg[u]+=1;deg[v]+=1;a,b=root(u),root(v);assert a!=b;par[a]=b
  assert deg[:k]==[2]*k
  P={}
  for u in range(k,k+16):
   if deg[u]:assert deg[u]==1;P.setdefault(root(u),[]).append(u-k)
  assert {root(u) for u in range(k)}==set(P)
  assert all(len(v)==2 for v in P.values())
  out.append(tuple(sorted(tuple(v) for v in P.values())))
 return tuple(out)

def match(v):
 if not v:yield ();return
 for i in range(1,len(v)):
  for p in match(v[1:i]+v[i+1:]):yield ((v[0],v[i]),)+p

def one_cycle(a,b):
 A={x:y for u,v in a for x,y in ((u,v),(v,u))};B={x:y for u,v in b for x,y in ((u,v),(v,u))}
 assert A.keys()==B.keys();x=min(A);seen={x};todo=[x]
 for u in todo:
  for v in A[u],B[u]:
   if v not in seen:seen.add(v);todo.append(v)
 return len(seen)==len(A)

p=pathlib.Path(__file__).resolve().parents[1]/'notes/square-monochrome-certificate.json'
cert=json.loads(p.read_text());orbits=set();counts=[]
for r in cert:
 R=set(r['rungs']);m=r['short'];assert m&15==15
 assert {i for i in range(4) if m>>(4+i)&1}==R
 for j in range(16):assert (m>>(8+j)&1)==int(j%2==0 and (j//2)%4 not in R)
 # dihedral subgroup preserving the two smoothing pairs 01 and 23
 orbit={frozenset((eps*i+t)%4 for i in R) for eps,t in ((1,0),(1,2),(-1,1),(-1,3))}
 assert not orbits&orbit;orbits|=orbit
 short=signature(False,m);long=[signature(True,b) for b in r['long']]
 if R:
  assert long==[short]
 else:
  assert all(z[1]==short[1] for z in long)
  v=sorted(i for pair in short[0] for i in pair)
  ex=[z for z in match(v) if one_cycle(short[0],z)]
  good=[sum(one_cycle(z[0],q) for z in long) for q in ex];assert good==[1]*48
  counts=[sum(one_cycle(z[0],q) for q in ex) for z in long];assert counts==[24,24]
required={frozenset(a+b) for a in ((),(0,),(1,)) for b in ((),(2,),(3,))};assert orbits==required
print('PASS: four canonical cases cover all nine possible rung-color choices. No-red-rung case: two witnesses partition all 48 exterior red matchings 24+24; exterior blue unchanged.')
