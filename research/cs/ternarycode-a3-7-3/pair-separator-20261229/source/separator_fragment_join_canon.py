"""Lift incompatible exact boundary signatures from distinct feasible fragments."""
from pair_interface_separator import *
from collections import Counter,defaultdict
from fast_row_isometry import canon_rows
from itertools import product,permutations
def canonical_fragments(a,b,c):
 A=pool(a)[0];Bpool=[w for w in pool(b) if all(not w[i+3] or R[a][1]>>i&1 or w[i+3]==1 for i in range(4))]
 Bpool=[w for w in Bpool if sum(x!=y for x,y in zip(A,w))>=3]
 masks=[]
 for B in Bpool:
  v,n,s=solve([a,b]+c,False,100000,{a:A,b:B})
  if v is not False:masks.append(sum(1<<i for i in range(4) if A[i+3] and B[i+3] and A[i+3]!=B[i+3]))
 if not masks or len(masks)==len(Bpool):return []
 pa,ua,*_=R[a];pb,ub,*_=R[b]
 # Use ordered separator; canonical prefix has zeros on first boundary and 1 for differing positions of second.
 n=sum(x!=y for x,y in zip(pa,pb));sp=[((ua>>i)&1, (ub>>i)&1) for i in range(4)]
 pp=tuple(sorted(sp,reverse=True));res=set()
 for pi in permutations(range(3)):
  if any((pa[k]!=pb[k])!=(i<n) for i,k in enumerate(pi)):continue
  opts=[]
  for k in pi:
   opts.append([p for p in permutations(range(3)) if p[pa[k]]==0 and p[pb[k]]==int(pa[k]!=pb[k])])
  for labs in product(*opts):
   for si in permutations(range(4)):
    if tuple(sp[k] for k in si)!=pp:continue
    def uperm(u):return sum(1<<i for i,k in enumerate(si) if u>>k&1)
    rows=tuple(sorted((tuple(labs[i][R[x][0][k]] for i,k in enumerate(pi)),uperm(R[x][1])) for x in [a,b]+c))
    mask=sum(1<<uperm(m) for m in masks)
    res.add(((n,uperm(ua),uperm(ub)),mask,rows))
 return res
def expand_rows(rows):
 # same orbit construction as local_core_library.expand, but accepts abstract rows.
 k=len(rows);p0=[tuple(row[0][c] for row in rows) for c in range(3)];opts=[]
 for col in p0:
  v={a:i for i,a in enumerate(sorted(set(col)))}
  opts.append([tuple(a[v[x]] for x in col) for a in permutations(range(3),len(v))])
 P=set()
 for q in product(*opts):
  for r in permutations(range(3)):P.add(tuple(tuple(q[i][j] for i in r) for j in range(k)))
 U={tuple(sum(1<<i for i,c in enumerate(q) if row[1]>>c&1) for row in rows) for q in permutations(range(4))}
 out=set()
 for p in P:
  for u in U:
   ci=[lookup.get((a,b),-1) for a,b in zip(p,u)]
   if -1 in ci:continue
   freq=Counter(ci)
   if any(v>len(D[x]) for x,v in freq.items()):continue
   out.add(tuple(sorted(D[x][v-1] for x,v in freq.items())))
 return out
def lift(q):return sorted(v for x in q for v in D[slotcat[x]][:D[slotcat[x]].index(x)+1])
if __name__=='__main__':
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
   for x,y in [(a,b),(b,a)]:
    for ty,mask,rows in canonical_fragments(x,y,c):fragments[ty].add((mask,rows))
 print('types',len(fragments),'fragments',sum(map(len,fragments.values())),flush=True)
 known=set(map(tuple,json.load(open('/tmp/a373-local-atlas6-clauses.json'))));known.update(map(tuple,json.load(open('/tmp/a373-phase2-cuts.json'))));known.update(map(tuple,json.load(open('/tmp/a373-joined-fragments-cuts.json'))))
 choices=set()
 for ty,fs in fragments.items():
  for (ma,A),(mb,B) in combinations(sorted(fs),2):
   if ma&mb:continue
   q=tuple(sorted((Counter(A)|Counter(B)).elements()))
   if len(q)<=6:continue
   choices.add(q)
 print('distinct abstract joined patterns',len(choices),flush=True)
 print('size histogram',Counter(map(len,choices)),flush=True)
 uniq={}
 for q in choices:
  if len(q)<=10:uniq.setdefault(canon_rows(q),q)
 choices=set(uniq.values());print('canonical short types',len(choices),Counter(map(len,choices)),flush=True)
 # short patterns first; cap actual expansion to a useful tractable batch
 results=[];new=set();t=time.monotonic();reps=[]
 for i,q in enumerate(sorted(choices,key=lambda q:(len(q),q))):
  if i>=1000 or time.monotonic()-t>80:break
  ex=expand_rows(q)-known
  if not ex:continue
  test=lift(min(ex));v,n,s=solve(test,False)
  assert v is False,(q,test,v)
  known|=ex;new|=ex;reps.append(dict(rows=q,representative=min(ex),new=len(ex)))
  print(i,len(q),'new',len(ex),'total',len(new),flush=True)
 json.dump(reps,open('/tmp/a373-joined-fragments2-reps.json','w'),indent=2);json.dump(sorted(new),open('/tmp/a373-joined-fragments2-cuts.json','w'))
 print('final',len(reps),len(new),time.monotonic()-t,flush=True)
