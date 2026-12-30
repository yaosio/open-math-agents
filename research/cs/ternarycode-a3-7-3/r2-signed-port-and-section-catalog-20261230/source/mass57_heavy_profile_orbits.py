"""Exact orbit quotient of feasible covered occupancy profiles under each
normalized heavy tuple's own prefix/tail Hamming stabilizer."""
from itertools import product,permutations
from collections import defaultdict,Counter
from pathlib import Path
import json
P=list(product(range(3),repeat=3));V=list(product(range(3),repeat=4));I={v:i for i,v in enumerate(V)};H=[0,4,8];hd=lambda a,b:sum(x!=y for x,y in zip(a,b));O=[i for i,p in enumerate(P) if i not in H and any(hd(p,P[j])==1 for j in H)]
G=[]
for p in permutations(range(3)):
 for f,b in product((0,1),repeat=2):
  def g(i):
   x,y,z=P[i]
   if f and x:x=3-x
   if b:y,z=z,y
   return P.index((x,p[y],p[z]))
  G.append([g(i) for i in range(27)])
S=[]
for l in Path('../scratch-cache/heavy-triple-covered-capacity-s3-survivors.txt').read_text().splitlines():
 a,*b=l.split(':');
 if int(a.split()[2])>=22:S.append([frozenset(map(int,x.split())) for x in b])
assert len(S)==59 and all(hs[0]==S[0][0] for hs in S)
# only materialize maps to actual heptads used in these 59 triples
wanted=set(h for hs in S for h in hs);maps=defaultdict(list);origin=V[min(S[0][0])]
for pp in permutations(range(4)):
 for sign in product((1,2),repeat=4):
  for t in V:
   def g(v):return I[tuple((sign[i]*(V[v][pp[i]]-origin[pp[i]])+t[i])%3 for i in range(4))]
   h=frozenset(g(x) for x in S[0][0]);
   if h in wanted:maps[h].append([g(x) for x in range(81)])
assert set(maps)==wanted and all(len(m)==12 for m in maps.values());print('wanted heptads',len(wanted),'maps',sum(map(len,maps.values())),flush=True)
profiles=defaultdict(dict)
for l in Path('/tmp/a373-heavy-fixed-mass57-arc-root-cheap.log').read_text().splitlines():
 if not l.startswith('profile '):continue
 s=l.split();i,a,b=map(int,s[1:4]);t=[2]*12;t[a]-=1;t[b]-=1;profiles[i][tuple(t)]=(a,b,int(s[5].split('->')[1]))
assert sum(map(len,profiles.values()))==349
out=[];gh=Counter()
for c,hs in enumerate(S):
 st=[];pset=set()
 for pg in G:
  ht=[H.index(pg[h]) for h in H]
  for m in maps[hs[ht[0]]]:
   if all(frozenset(m[x] for x in hs[j])==hs[ht[j]] for j in range(3)):
    st.append((pg,m));pset.add(tuple(O.index(pg[q]) for q in O))
 assert st and pset;gh[len(st)]+=1;d=profiles[c];seen=set();orb=[]
 for t0 in sorted(d):
  if t0 in seen:continue
  orbit=set()
  for p in pset:
   t=[0]*12
   for i,j in enumerate(p):t[j]=t0[i]
   orbit.add(tuple(t))
  assert orbit<=set(d) and not orbit&seen;seen|=orbit
  rep=min(orbit,key=lambda t:(d[t][2],d[t]));a,b,n=d[rep];orb.append({'rep':[a,b],'nopts':n,'orbit':[d[t][:2] for t in sorted(orbit)]})
 assert seen==set(d);out.append({'case':c,'stabilizer':len(st),'prefix_maps':len(pset),'orbits':orb});print('case',c,'literal',len(d),'orbits',len(orb),'stabilizer',len(st),flush=True)
Path('/tmp/a373-mass57-heavy-profile-orbits.json').write_text(json.dumps(out,indent=2));print('TOTAL literal',sum(len(d) for d in profiles.values()),'orbits',sum(len(z['orbits']) for z in out),'stabilizers',gh,flush=True)
