# Independent replay with no centroid/shear gauge fixing and low-pivot elimination.
import json,collections
P=[list(map(int,l.split()[1:])) for l in open('a50-rank5-live-reps.txt')]
data=collections.defaultdict(set)
for l in open('a50-rank5-live-char-all.log'):
 if l.startswith('LIFT'):
  w=list(map(int,l.split()[1:]));data[w[0],w[1]].add(tuple(w[2:]))
def hbase(u):
 h=[0]
 for a in range(1,32):
  if (u&a).bit_count()%2==0 and a not in h:h.extend(v^a for v in h[:])
 return h
def depcols(ys):
 # direct affine dependencies via enumerate all subset XOR, then choose a basis
 # at most 15 odd active positions here
 weights=[32|y for y in ys];m=len(ys);span={0:0};rels=[]
 for i,c in enumerate(weights):
  v=1<<i
  if c in span:rels.append(v^span[c])
  else:
   span.update({k^c:t^v for k,t in list(span.items())})
 return [sum(1<<ys[i] for i in range(m) if r>>i&1) for r in rels]
for i,p in enumerate(P):
 var={(y,j):5*y+j for y in range(32) for j in range(5)};N=160;R=1<<N
 cons=[]
 for u in range(1,32):
  H=hbase(u);odd=[y for y in H if y and p[y]&1]
  rel=depcols(odd)+[1<<y for y in H if p[y] and (y==0 or p[y]%2==0)]
  rows=[sum(1<<var[y,j] for y in H if r>>y&1 for j in range(5) if u>>j&1) for r in rel]
  dom=set()
  for g in data[i,u]:
   par=sum(((((p[y]-g[a]) if y==0 else (p[y]-g[a])//2)&1)<<y) for a,y in enumerate(H))
   dom.add(tuple((r&par).bit_count()%2 for r in rel))
  cons.append((rows,dom))
 def extend(B,rows,rhs):
  D=B.copy()
  for x,b in zip(rows,rhs):
   x|=b*R
   while x&(R-1):
    j=(x&-x).bit_length()-1
    if j in D:x^=D[j]
    else:D[j]=x;break
   else:
    if x:return None
  return D
 nodes=[0]
 def rec(B,left):
  nodes[0]+=1
  if not left:return True
  options=[]
  for u in left:
   rows,dom=cons[u];cand=[d for r in dom if (d:=extend(B,rows,r)) is not None]
   if not cand:return False
   options.append((len(cand),-u,cand))
  _,neg,C=min(options,key=lambda x:x[:2]);u=-neg
  return any(rec(c,[v for v in left if v!=u]) for c in C)
 assert not rec({},list(range(31)))
 print('PASS no gauge-fixed variables, profile',i,'nodes',nodes[0],flush=True)
