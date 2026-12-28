# Full switching-connected component modulo output EA (Edel–Pott seed).
# Quotient out the elementary affine/EA switches instead of enumerating all h.
from itertools import combinations
from collections import Counter
import json,time
F=[0,19,27,52,6,19,31,54,56,16,53,51,14,32,19,19,0,31,60,31,58,35,4,33,49,21,27,17,59,25,1,13,2,35,14,1,28,59,0,9,15,21,7,33,33,61,43,11,19,62,56,59,49,26,10,15,23,1,56,18,5,21,40,4]
q=64
P4=[]
for a,b,c in combinations(range(q),3):
 x=a^b^c
 if x<c:continue
 P4.append((a,b,c,x,(1<<a)|(1<<b)|(1<<c)|(1<<x)))
assert len(P4)==10416
def rem(x,B):
 while x:
  i=x.bit_length()-1
  if i not in B:return x
  x^=B[i]
 return 0
def insert(x,B):
 y=rem(x,B)
 if y:B[y.bit_length()-1]=y;return True
 return False
def data(F):
 planes=[[] for _ in range(q)];inc=[[0]*q for _ in range(q)];cnt=[[0]*q for _ in range(q)]
 for a,b,c,x,p in P4:
  s=F[a]^F[b]^F[c]^F[x];assert s
  planes[s].append(p)
  for y in (a,b,c,x):inc[y][s]^=p;cnt[y][s]+=1
 return planes,inc,cnt
def span(rows):
 B={}
 for p in rows:insert(p,B)
 return B
def null(B):
 for i in range(q):
  if i in B:continue
  h=1<<i
  for p in sorted(B):
   if (h&B[p]).bit_count()%2:h|=1<<p
  assert all(not ((h&r).bit_count()%2) for r in B.values())
  yield h
def switch(F,d,h):return [x^(d*((h>>i)&1)) for i,x in enumerate(F)]
def trivial(F,d):
 # h affine in x plus component of F annihilating d.
 B=span([(1<<q)-1]+[sum(1<<x for x in range(q) if x>>i&1) for i in range(6)])
 for b in range(1,q):
  if not (b&d).bit_count()%2:
   insert(sum(1<<x for x in range(q) if (F[x]&b).bit_count()%2),B)
 assert len(B)==12
 return B
def reps(F,d,B):
 T=trivial(F,d);extra=[]
 for h in null(B):
  if insert(h,T):extra.append(h)
 assert len(T)==q-len(B)
 R=[0]
 for h in extra:R += [h^x for x in R]
 return R
def canonical(F):
 # Remove uniquely determined affine summand, then choose the first
 # independent output vectors as basis. Invariant under output GL.
 c=F[0];B=[F[1<<i]^c for i in range(6)]
 lin=[0]*q
 for x in range(1,q):
  k=(x&-x).bit_length()-1
  lin[x]=lin[x^(1<<k)]^B[k]
 H=[v^c^lin[x] for x,v in enumerate(F)]
 coord={0:0};rank=0
 for y in H:
  if y in coord:continue
  coord.update({z^y:v^(1<<rank) for z,v in list(coord.items())})
  rank+=1
 assert rank==6
 return tuple(coord[y] for y in H)
def verify_parity(F):
 _,_,cnt=data(F)
 return all(cnt[a][c]%2 for a in range(q) for c in range(1,q))
import pynauty,struct
Y3=[(a,b,a^b) for a in range(1,q) for b in range(a+1,q) if a^b>b]
assert len(Y3)==651
def ea_key(F):
 # Refine input and output colors using the exclude count matrix.
 # EA maps permute the rows and nonzero offset columns, so canonical.
 cnt=[[0]*q for _ in range(q)]
 dvals=[]
 for a,b,c,x,p in P4:
  d=F[a]^F[b]^F[c]^F[x];assert d;dvals.append(d)
  for y in (a,b,c,x):cnt[y][d]+=1
 def ids(sig):
  m={v:i for i,v in enumerate(sorted(set(sig)))}
  return [m[v] for v in sig]
 ci=[0]*q;co=[0]*(q-1)
 while True:
  i2=ids([(ci[a],tuple(sorted((co[d-1],cnt[a][d]) for d in range(1,q)))) for a in range(q)])
  o2=ids([(co[d-1],tuple(sorted((ci[a],cnt[a][d]) for a in range(q)))) for d in range(1,q)])
  if len(set(ci))==len(set(i2)) and len(set(co))==len(set(o2)):
   ci,co=i2,o2;break
  ci,co=i2,o2
 # Fully distinguished colors permit exact canonical adjacency without nauty.
 if len(set(ci))==q and len(set(co))==q-1:
  plane=sorted(tuple(sorted(ci[i] for i in (a,b,c,x)))+(q+co[d-1],) for (a,b,c,x,p),d in zip(P4,dvals))
  lines=sorted(tuple(sorted(q+co[i-1] for i in y)) for y in Y3)
  return b'F'+bytes(v for row in plane+lines for v in row)
 inp=set(range(q));out=set(range(q,2*q-1));start=2*q-1
 pl=set(range(start,start+len(P4)));yl=set(range(start+len(P4),start+len(P4)+len(Y3)))
 N=start+len(P4)+len(Y3)
 adj={i:[] for i in range(N)}
 colors={}
 def col(i,key):colors.setdefault(key,set()).add(i)
 for i in range(q):col(i,(0,ci[i]))
 for i in range(1,q):col(q+i-1,(1,co[i-1]))
 def node(i,nb):
  adj[i]=list(nb)
  for v in nb:adj[v].append(i)
 for i,((a,b,c,x,p),d) in enumerate(zip(P4,dvals),start):
  node(i,(a,b,c,x,q+d-1))
  col(i,(2,tuple(sorted(ci[j] for j in (a,b,c,x))),co[d-1]))
 for i,(a,b,c) in enumerate(Y3,start+len(P4)):
  node(i,(q+a-1,q+b-1,q+c-1))
  col(i,(3,tuple(sorted(co[j-1] for j in (a,b,c)))))
 G=pynauty.Graph(N,adjacency_dict=adj,vertex_coloring=[colors[k] for k in sorted(colors)])
 lab=pynauty.canon_label(G)
 inv=[0]*N
 for i,j in enumerate(lab):inv[j]=i
 rows=[]
 for j in lab:
  if j in pl or j in yl:rows.extend(sorted(inv[k] for k in adj[j]))
 # Plane/line row order and initial color-category boundaries are invariant.
 return b'N'+struct.pack("<"+"H"*len(rows),*rows)
t=time.perf_counter();c0=ea_key(F)
print("first key",len(c0),time.perf_counter()-t,flush=True)
# Test an input-affine change plus output linear+affine change.
G=[F[x^17]^((x&1)*3)^11 for x in range(q)]
assert ea_key(G)==c0
print("EA control match",time.perf_counter()-t,flush=True)
seen={c0};todo=[canonical(F)];edges=0;i=0;cache=set(todo)
while i<len(todo):
 G=todo[i];i+=1
 planes,inc,cnt=data(G)
 if not all(cnt[a][c]%2 for a in range(q) for c in range(1,q)):
  print("EVEN EXCLUDE FOUND",G);raise SystemExit
 for d in range(1,q):
  B=span(planes[d])
  if len(B)==52:continue
  for h in reps(G,d,B)[1:]:
   H=canonical(switch(G,d,h));edges+=1
   if H in cache:continue
   cache.add(H)
   key=ea_key(H)
   if key not in seen:
    seen.add(key);todo.append(H)
 print("processed",i,"discovered",len(todo),"normalized maps",len(cache),"edges",edges,"seconds",time.perf_counter()-t,flush=True)
 if len(todo)>100 or time.perf_counter()-t>120:
  print("CAP, not a closure");break
else:
 print("EXACT CLOSED EA COMPONENT",len(todo),"representatives",edges,"edges")
 print("All maps have odd excludes")
with open("apn-distance-one/switch_ea_component.json","w") as f:json.dump({"closed":i==len(todo),"processed":i,"edges":edges,"representatives":todo},f)
