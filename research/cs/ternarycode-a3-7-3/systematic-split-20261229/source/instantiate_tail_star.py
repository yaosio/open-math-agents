"""Lift independently verified occupancy profiles at all81 tail locations."""
from tail_fiber_master import *
import json,itertools
J=json.load(open('/tmp/a373-tail-star-atlas.json'))
if __name__=='__main__':
 cap=int(sys.argv[1]);tag=sys.argv[2];Z=json.load(open(f'/tmp/a373-tail-{tag}-map.json'))['Z'];known=set();stats=[]
 for n in range(cap+1):
  Q=J[str((cap,n))]['extra'];before=len(known)
  for q in Q:
   # Pair order and sign swap are precisely the four-axis tail stabilizer.
   profiles={tuple(sum([list(p) if not (m>>j&1) else list(p)[::-1] for j,p in enumerate(a)],[])) for a in itertools.permutations(q) for m in range(16)}
   for i,y in enumerate(T):
    nn=[]
    for j in range(4):
     for t in (1,2):z=list(y);z[j]=(z[j]+t)%3;nn.append(ti[tuple(z)])
    for p in profiles:
     v=[Z[i][n-1]] if n else []
     v+=[Z[a][b-1] for a,b in zip(nn,p) if b]
     known.add(tuple(sorted(v)))
  stats.append((n,len(Q),len(known)-before))
 print('cap',cap,'new profile types and clauses',stats,'total',len(known),flush=True)
 f=Path(f'/tmp/a373-tail-{tag}-master.cnf');ss=f.read_text().splitlines();nv=int(ss[0].split()[2]);cl=ss[1:]
 cl+=[' '.join(str(-x) for x in q)+' 0' for q in sorted(known)]
 # Preserve prior certified cores in this exact branch.
 old=Path(f'/tmp/a373-tail-{tag}-manifest.json')
 if old.exists():
  G=[[ti[tuple(y[j]*s%3 for j,s in zip(p,v))] for y in T] for p in permutations(range(4)) for v in product([1,2],repeat=4)]
  zi={x:(i,k) for i,row in enumerate(Z) for k,x in enumerate(row)};C=set()
  for r in json.load(open(old)):
   assert r['verified'];d={}
   for x in r['core']:i,k=zi[x];d[i]=max(d.get(i,-1),k)
   C.update(tuple(sorted(Z[g[i]][k] for i,k in d.items())) for g in G)
  cl+=[' '.join(str(-x) for x in q)+' 0' for q in sorted(C)];print('restored cores',len(C),flush=True)
 Path(f'/tmp/a373-tail-{tag}-star-master.cnf').write_text(f'p cnf {nv} {len(cl)}\n'+'\n'.join(cl)+'\n')
 json.dump(sorted(known),open(f'/tmp/a373-tail-{tag}-star-cuts.json','w'))
