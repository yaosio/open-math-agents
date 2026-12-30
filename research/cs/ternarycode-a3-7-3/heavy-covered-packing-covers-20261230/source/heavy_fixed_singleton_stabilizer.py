from itertools import product,permutations
from pathlib import Path
import json,time
P=list(product(range(3),repeat=3));V=list(product(range(3),repeat=4));idx={v:i for i,v in enumerate(V)};H=[0,4,8];D=lambda x,y:sum(a!=b for a,b in zip(x,y));O=[i for i,p in enumerate(P) if i not in H and any(D(p,P[j])==1 for j in H)];S=[]
for l in Path('../scratch-cache/heavy-triple-covered-capacity-s3-survivors.txt').read_text().splitlines():
 a,*b=l.split(':')
 if int(a.split()[2])>=23:S.append([frozenset(map(int,x.split())) for x in b])
assert len(S)==3
PG=[]
for p in permutations(range(3)):
 for f,b in product((0,1),repeat=2):
  def g(i):
   x,y,z=P[i]
   if f and x:x=3-x
   if b:y,z=z,y
   return P.index((x,p[y],p[z]))
  PG.append([g(i) for i in range(27)])
assert len(PG)==24
for c,k in ((0,0),(1,3),(2,1),(2,3)):
 hs=S[c];PG0=[p for p in PG if p[O[k]]==O[k]];pairs=[];t=time.monotonic()
 # Map first heavy source tail set to some target heavy set; only seven anchor targets for each coordinate permutation/sign.
 origin=V[min(hs[0])]
 for pg in PG0:
  ht=[H.index(pg[h]) for h in H]
  for pp in permutations(range(4)):
   for sign in product((1,2),repeat=4):
    for a in hs[ht[0]]:
     t0=V[a];m=[idx[tuple((sign[i]*(x[pp[i]]-origin[pp[i]])+t0[i])%3 for i in range(4))] for x in V]
     if all(frozenset(m[x] for x in hs[j])==hs[ht[j]] for j in range(3)):pairs.append((pg,m))
 assert len(set((tuple(a),tuple(b)) for a,b in pairs))==len(pairs)
 print(c,k,'prefix maps',len(PG0),'stabilizer',len(pairs),'secs',time.monotonic()-t,flush=True);Path(f'/tmp/a373-heavy-case{c}-single{k}-stabilizer.json').write_text(json.dumps(pairs))
 Path(f'/tmp/a373-heavy-case{c}-single{k}-stabilizer.txt').write_text(''.join(' '.join(map(str,p+m))+'\n' for p,m in pairs))
