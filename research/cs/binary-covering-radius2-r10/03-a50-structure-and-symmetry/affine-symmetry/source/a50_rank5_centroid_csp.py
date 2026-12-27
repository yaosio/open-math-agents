import json,collections
P=[list(map(int,l.split()[1:])) for l in open('a50-rank5-live-reps.txt')]
G=collections.defaultdict(list)
for l in open('a50-rank5-live-char-all.log'):
 if l.startswith('LIFT'):
  w=list(map(int,l.split()[1:]));G[w[0],w[1]].append(w[2:])
def ker_columns(items):
 basis={};rels=[]
 for col,tag in items:
  v=col
  while v:
   j=v.bit_length()-1
   if j in basis:v^=basis[j][0];tag^=basis[j][1]
   else:basis[j]=(v,tag);break
  if not v:rels.append(tag)
 return rels
def Hbasis(u):
 H=[0]
 for x in range(1,32):
  if (u&x).bit_count()%2==0 and x not in H:H += [y^x for y in H]
 assert len(H)==16
 return H
for id,p in enumerate(P):
 # Canonical representatives modulo each moving direction; fixed centroid has 5 coordinates.
 var={};n=0
 for y in range(32):
  if not p[y]:continue
  pivot=(y&-y).bit_length()-1 if y else -1
  for j in range(5):
   if j!=pivot:var[y,j]=n;n+=1
 R=1<<n
 def row(y,u):return sum(1<<i for (a,j),i in var.items() if a==y and (u>>j&1))
 # Gauge image of affine shear x -> x + c + L y on odd moving layers.
 gauge={}
 for coord in range(6):
  for bit in range(5):
   z=0
   for y in range(1,32):
    if p[y]%2==0:continue
    if coord<5 and not(y>>coord&1):continue
    t=1<<bit
    if t&(y&-y):t^=y
    z|=sum(1<<i for (a,j),i in var.items() if a==y and t>>j&1)
   while z:
    k=z.bit_length()-1
    if k in gauge:z^=gauge[k]
    else:gauge[k]=z;break
 def add(B,x):
  while x&(R-1):
   j=(x&(R-1)).bit_length()-1
   if j in B:x^=B[j]
   else:B[j]=x;return True
  return x==0
 init={}
 for j in gauge:assert add(init,1<<j)
 cons={}
 for u in range(1,32):
  H=Hbasis(u)
  odd=[y for y in H if y and p[y]%2]
  rel=ker_columns([((32|y),1<<y) for y in odd])
  rel += [1<<y for y in H if p[y] and (not y or p[y]%2==0)]
  rows=[]
  for z in rel:
   r=0
   for y in H:
    if z>>y&1:r^=row(y,u)
   rows.append(r)
  domain=set()
  for g in G[id,u]:
   Pmask=0
   for a,y in enumerate(H):
    bit=(p[y]-g[a])&1 if y==0 else ((p[y]-g[a])//2)&1
    Pmask|=bit<<y
   domain.add(tuple((z&Pmask).bit_count()&1 for z in rel))
  cons[u]=(rows,sorted(domain))
 print('profile',id,'vars',n,'gauge',len(gauge),'domain sizes',[len(cons[u][1]) for u in cons],flush=True)
 nodes=0;leaves=[];prune=0
 def rec(B,left):
  global nodes,prune
  nodes+=1
  if not left:
   leaves.append(B);return
  choices=None;chosen=None
  # Dedupe equivalent equation systems when different g patterns project to same RHS.
  for u in left:
   rows,domain=cons[u];opts=[];seen=set()
   for v in domain:
    T=B.copy()
    if all(add(T,x|(R*b)) for x,b in zip(rows,v)):
     sig=tuple(sorted(T.items()))
     if sig not in seen:seen.add(sig);opts.append(T)
   if not opts:prune+=1;return
   if choices is None or len(opts)<len(choices):
    chosen=u;choices=opts
    if len(opts)==1:break
  rem=[u for u in left if u!=chosen]
  for T in choices:rec(T,rem)
 rec(init,list(cons))
 print('result',id,'nodes',nodes,'prune',prune,'leaves',len(leaves),'free histogram',collections.Counter(n-len(B) for B in leaves),flush=True)
 answer=dict(id=id,n=n,var=[(y,j,i) for (y,j),i in var.items()],gauge=list(gauge),leaves=[[[j,str(x)] for j,x in sorted(B.items())] for B in leaves])
 json.dump(answer,open(f'a50-rank5-centroid-{id}.json','w'))
