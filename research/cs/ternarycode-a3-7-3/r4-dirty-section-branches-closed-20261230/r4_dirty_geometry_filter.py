"""Filter the exact three-five-one-low descriptor families using mixed section catalogues.
For exploratory partial catalogue this is NOT a valid exclusion; use --complete only
after complete clean+dirty catalogues have been verified."""
import sys,json,itertools
from collections import defaultdict,Counter
G=json.load(open(sys.argv[1]));clean_edges=defaultdict(set);dirty_edges=defaultdict(set)
for l in open(sys.argv[2]):
 if l.startswith('edge '):
  _,a,b,f,g,c,e,n=l.split();clean_edges[tuple(map(int,(f,g,c,e)))].add((int(a),int(b)))
for l in open(sys.argv[3]):
 if l.startswith('edge '):
  _,a,b,z,n=l.split();sig=tuple(tuple(v) for v in json.loads(z));dirty_edges[sig].add((int(a),int(b)))
def canoncol(vals):
 d={};return tuple(-1 if x is None else d.setdefault(x,len(d)) for x in vals)
def signature(rows,i,j):
 col=[canoncol([r.get(h) for r in rows]) for h in range(7)]
 return tuple([col[i],col[j]]+sorted(col[h] for h in range(7) if h not in (i,j)))
def marks(ex,A):
 rowopts=[]
 for t,m in A:
  unmatched=[h for h in range(4) if (t&~m)>>h&1];opts=[]
  for signs in itertools.product((1,2),repeat=max(0,len(unmatched)-1)):
   z={h:0 for h in range(4) if m>>h&1};z.update(zip(unmatched,(1,)+signs));opts.append(z)
  rowopts.append(opts)
 exceptional=[h for h in range(4) if ex>>h&1];exopts=[]
 def add(v):
  if len(v)==len(exceptional):exopts.append(dict(zip(exceptional,v)));return
  for a in range(min(2,max(v,default=-1)+1)+1):add(v+[a])
 add([])
 for rows in itertools.product(*rowopts,exopts):
  H=tuple({i:r[h] for i,r in enumerate(rows) if h in r} for h in range(4))
  if len({tuple(sorted(x.items())) for x in H})==4:yield H
sur=[];hist=Counter();assignments=0;pair_reject=0;clique_reject=0
for ex,A in G:
 leaves=[i for i,(t,m) in enumerate(A) if (m&7).bit_count()==1]
 owner={i:(A[i][1]&7).bit_length()-1 for i in leaves}
 dirty={i for i in leaves if A[i][1]&8}
 possible=False
 for H in marks(ex,A):
  assignments+=1;C={}
  for i,j in itertools.combinations(leaves,2):
   X,Y=H[owner[i]],H[owner[j]]
   if i in dirty or j in dirty:
    rows=[X]+([H[3]] if i in dirty else [])+[Y]+([H[3]] if j in dirty else [])
    V=dirty_edges[signature(rows,i,j)]
   else:
    f=0 if j not in X else (1 if X[j]==0 else 2);g=0 if i not in Y else (1 if Y[i]==0 else 2)
    S=(X.keys()&Y.keys())-{i,j};V=clean_edges[(f,g,len(S),sum(X[h]==Y[h] for h in S))]
   if not V:break
   C[i,j]=V;C[j,i]={(b,a) for a,b in V}
  else:
   domains={i:set.intersection(*[{a for a,b in C[i,j]} for j in leaves if j!=i]) for i in leaves}
   def rec(U,A):
    if not U:return True
    i=min(U,key=lambda i:len(domains[i]))
    for a in domains[i]:
     if all((a,b) in C[i,j] for j,b in A.items()):
      A[i]=a
      if rec(U-{i},A):return True
      del A[i]
    return False
   if rec(set(leaves),{}):possible=True;break
   clique_reject+=1;continue
  pair_reject+=1
 if possible:sur.append((ex,A));hist[(len(leaves),len(dirty))]+=1
print('COMPLETE' if '--complete' in sys.argv else 'PARTIAL CATALOG ONLY', 'geometries',len(G),'survivors',len(sur),'label assignments',assignments,'pair rejects',pair_reject,'clique rejects',clique_reject)
for key,n in sorted(hist.items()):print('hist',*key,n)
json.dump(sur,open(sys.argv[4],'w'))
