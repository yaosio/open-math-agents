"""Conditional boundary signatures in support master; avoids materializing pairwise joined clauses."""
from separator_fragment_join import *
from pathlib import Path
def fragments_from_cores():
 data=[r['q'] for r in json.load(open('/tmp/a373-learned-local-reps.json'))]+[r['minimized'] for r in json.load(open('/tmp/a373-incremental-manifest.json'))]+[r['closure'] for r in json.load(open('/tmp/a373-phase-corrected-manifest.json'))]
 fragments=defaultdict(set)
 for q in data:
  G={x:{y for y in q if x!=y and interaction(x,y)} for x in q}
  opts=[]
  for a,b in combinations(q,2):
   if not R[a][1]&R[b][1]:continue
   cc=components(set(q)-{a,b},G)
   if len(cc)>=2:opts.append((max(map(len,cc)),a,b,cc))
  if not opts:continue
  _,a,b,cc=min(opts)
  for c in cc:
   if len(c)>int(sys.argv[2])-2:continue
   for x,y in [(a,b),(b,a)]:
    for ty,mask,rows in canonical_fragments(x,y,c):fragments[ty].add((mask,rows))
 return fragments
def placements(ty,mask,rows):
 n,ua,ub=ty;pa=(0,0,0);pb=(1,)*n+(0,)*(3-n)
 rr=((pa,ua),(pb,ub))+tuple(rows)
 # orbit transformations on all rows including ordered boundary
 p0=[tuple(row[0][c] for row in rr) for c in range(3)]
 opts=[]
 for col in p0:
  v={a:i for i,a in enumerate(sorted(set(col)))}
  opts.append([tuple(a[v[x]] for x in col) for a in permutations(range(3),len(v))])
 P=set()
 for q in product(*opts):
  for r in permutations(range(3)):P.add(tuple(tuple(q[i][j] for i in r) for j in range(len(rr))))
 U=set()
 for q in permutations(range(4)):
  def perm(u):return sum(1<<i for i,c in enumerate(q) if u>>c&1)
  U.add((tuple(perm(row[1]) for row in rr),sum(1<<perm(m) for m in range(16) if mask>>m&1)))
 for p in P:
  for u,m in U:
   ci=[lookup.get((a,b),-1) for a,b in zip(p,u)]
   if -1 in ci:continue
   a,b=sorted(ci[:2]);freq=Counter(ci[2:])
   if any(v>len(D[x]) for x,v in freq.items()):continue
   q=tuple(sorted(D[x][v-1] for x,v in freq.items()))
   yield (a,b,q,m)
if __name__=='__main__':
 fn=Path('/tmp/a373-two-center-localmaster-base.cnf');txt=fn.read_text().splitlines();nv=int(txt[0].split()[2]);cl=txt[1:]
 F=fragments_from_cores();print('fragments',sum(map(len,F.values())),Counter(len(r) for fs in F.values() for m,r in fs),flush=True)
 # Normalize fragment isometries relative to fixed boundary using placement set dedup.
 rules=set();t=time.monotonic()
 for ty,fs in F.items():
  for mask,rows in fs:
   rules.update(placements(ty,mask,rows))
 print('placements',len(rules),'seconds',time.monotonic()-t,flush=True)
 sigs={};extra=[]
 def add(*xs):extra.append(' '.join(map(str,xs))+' 0')
 for a,b,q,m in sorted(rules):
  if (a,b) not in sigs:
   # Some fragments may share the same category boundary: need two different occupied slots.
   p,u,*_=cats[a];r,v,*_=cats[b];d=sum(i!=j for i,j in zip(p,r))+(u^v).bit_count();o=u&v
   vals=[z for z in range(16) if z&o==z and d+z.bit_count()>=3]
   if not vals:continue
   sigs[a,b]={}
   for z in vals:nv+=1;sigs[a,b][z]=nv
   vs=list(sigs[a,b].values());add(*vs)
   for x,y in combinations(vs,2):add(-x,-y)
  a0=sigs[a,b];allowed=[v for z,v in a0.items() if m>>z&1]
  if len(allowed)==len(a0):continue
  add(*[-x for x in q],*allowed)
 print('boundary pairs',len(sigs),'additional clauses',len(extra),'total vars',nv,flush=True)
 Path('/tmp/a373-interface-master.cnf').write_text(f'p cnf {nv} {len(cl)+len(extra)}\n'+'\n'.join(cl+extra)+'\n')
 # Save rules for independent replay. One rule asserts one mask, no external proof assumptions.
 json.dump([(a,b,q,m) for a,b,q,m in sorted(rules)],open('/tmp/a373-interface-master-rules.json','w'))
