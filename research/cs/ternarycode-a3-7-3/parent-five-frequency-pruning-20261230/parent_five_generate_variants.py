"""Diversify 99-code parents by exact two-hidden-trit recoloring of a fixed
five-projection; block both the original normalized labeling and its
transpose (trivial hidden-coordinate isometry). Test distinct parent groups
with many surviving expansion prefixes, preserving real d>=3 throughout.
No new 100 from these variants until independently checked actual answer.
"""
import sys,itertools as I,json,subprocess,collections as C
from pathlib import Path
from fixed_projected_coloring import build,F
cad,meta,surv,out,limit,cap=sys.argv[1:7];limit=int(limit);cap=int(cap)
J=json.load(open(meta));P=J['parents'];T=J['projections'];W=list(I.product(range(3),repeat=7));ix={w:i for i,w in enumerate(W)}
count=C.Counter(tuple(map(int,l.split()[:2])) for l in open(surv))
groups=[];seenp=set()
for pt,n in count.most_common():
 if pt[0] in seenp:continue
 seenp.add(pt[0]);groups.append((pt,n))
 if len(groups)>=limit:break
root=Path('/tmp/a373-parent-five-variant');root.mkdir(exist_ok=True);cnf=root/'temp.cnf';log=root/'temp.out'
known={tuple(sorted(a)) for a in P};knownproj=set()
for A in P:
 for t in T:knownproj.add(tuple(sorted(sum(W[w][j]*3**(4-k) for k,j in enumerate(t)) for w in A)))
ans=[];novel=set();unknown=0;sat=0
for k,((p,t),n) in enumerate(groups):
 A=[W[w] for w in P[p]];vis=T[t];omit=[j for j in range(7) if j not in vis];Z=[tuple(w[j] for j in vis) for w in A];Cnf,Y=build(Z)
 edge=next(((i,j) for i,j in I.combinations(range(99),2) if sum(a!=b for a,b in zip(Z[i],Z[j]))==1),None)
 # build() fixes first d1 edge: both colors at i=0, j=1.
 maps=[]
 for c in range(2):
  if edge is not None:
   a,b=[A[i][omit[c]] for i in edge];assert a!=b;maps.append({a:0,b:1,3-a-b:2})
  else:maps.append({a:a for a in range(3)})
 base=[tuple(maps[c][w[omit[c]]] for c in range(2)) for w in A]
 for B in (base,[(b,a) for a,b in base]):Cnf.add(*[-Y[i][c][B[i][c]] for i in range(99) for c in range(2)])
 # One-hot exact clause above blocks the two full normalized labelings.
 Cnf.dump(cnf)
 with log.open('w') as f:r=subprocess.run([cad,'-q','-c',str(cap),str(cnf)],stdout=f,stderr=subprocess.STDOUT).returncode
 if r==10:
  sat+=1;v={int(z) for l in log.read_text().splitlines() if l.startswith('v ') for z in l.split()[1:] if z!='0'};B=[]
  for z,yy in zip(Z,Y):
   w=[0]*7
   for j,a in zip(vis,z):w[j]=a
   for j,row in zip(omit,yy):w[j]=next(a for a,u in enumerate(row) if u in v)
   B.append(ix[tuple(w)])
  B=tuple(sorted(B));assert len(set(B))==99 and all(sum(x!=y for x,y in zip(W[a],W[b]))>=3 for a,b in I.combinations(B,2))
  if B not in known:
   known.add(B);ans.append(B)
   for t2 in T:
    q=tuple(sorted(sum(W[w][j]*3**(4-i) for i,j in enumerate(t2)) for w in B))
    if q not in knownproj:novel.add(q);knownproj.add(q)
 elif r==0:unknown+=1
 if (k+1)%10==0:print('tested',k+1,'sat',sat,'unknown',unknown,'new parents',len(ans),'new five projections',len(novel),flush=True)
json.dump(ans,open(out,'w'));print('END tested',len(groups),'sat',sat,'unknown',unknown,'new parents',len(ans),'new five projections',len(novel),flush=True)
