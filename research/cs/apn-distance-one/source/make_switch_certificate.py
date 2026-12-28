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
U=[sum(1<<x for x in range(q) if ((a&x).bit_count()+b)%2) for a in range(q) for b in [0,1]]
Uset=set(U);Uc=[v for v in U if v.bit_count()==q//2]
assert len(Uc)==126
def ea_key(F):
 # Code C=<1,x_i,F_i(x)> and marked affine-input subcode U=<1,x_i>.
 # A coordinate permutation preserving (C,U) is exactly the EA equivalence.
 # Use only invariant low-weight levels spanning C together with U.
 C=list(U)
 for i in range(6):
  w=sum(1<<x for x in range(q) if F[x]>>i&1)
  C += [w^u for u in C]
 assert len(set(C))==8192
 levels={}
 for w in C:
  if w not in Uset:levels.setdefault(w.bit_count(),[]).append(w)
 B=span(U);selected=[]
 for k in sorted(levels):
  R=levels[k]
  for w in R:insert(w,B)
  selected.extend(R)
  if len(B)==13:break
 assert len(B)==13
 words=Uc+selected;N=q+len(words)
 adj={i:[] for i in range(N)};groups={ (0,0):set(range(q)),(1,q//2):set(range(q,q+len(Uc)))}
 for i,w in enumerate(words,q):
  if i>=q+len(Uc):groups.setdefault((2,w.bit_count()),set()).add(i)
  while w:
   b=(w&-w).bit_length()-1;w^=1<<b;adj[i].append(b);adj[b].append(i)
 G=pynauty.Graph(N,adjacency_dict=adj,vertex_coloring=[groups[k] for k in sorted(groups)])
 lab=pynauty.canon_label(G)
 order=[i for i in lab if i<q];assert len(order)==q
 def perm(w):return sum(1<<j for j,x in enumerate(order) if w>>x&1)
 # Compact, exact byte certificate; reconstruct both marked code spaces.
 return struct.pack("<"+"Q"*(len(words)),*(sorted(map(perm,Uc))+sorted(map(perm,selected)))),order
t=time.perf_counter()
D=json.load(open("apn-distance-one/switch_ea_component.json"))
assert D["closed"]
R=[tuple(x) for x in D["representatives"]]
assert len(R)==12
where={}
for i,G in enumerate(R):
 k,order=ea_key(G);assert k not in where;where[k]=(i,order)
cache={};edges=[]
for i,G in enumerate(R):
 planes,inc,cnt=data(G)
 for d in range(1,q):
  B=span(planes[d])
  if len(B)==52:continue
  for h in reps(G,d,B)[1:]:
   H=canonical(switch(G,d,h))
   if H not in cache:
    k,ordH=ea_key(H)
    assert k in where
    j,ordR=where[k]
    phi=[None]*q
    for x,y in zip(ordH,ordR):phi[x]=y
    vals=[phi[0]]+[phi[1<<k] for k in range(6)]
    for x in range(q):
     y=vals[0]
     for k in range(6):
      if x>>k&1:y^=vals[k+1]^vals[0]
     assert phi[x]==y
    cache[H]=(j,vals)
   j,vals=cache[H]
   edges.append([i,d,h,j,vals])
 print(i+1,len(edges),time.perf_counter()-t,flush=True)
assert len(edges)==D["edges"]
with open("apn-distance-one/edel_switch_certificate.json","w") as f:
 json.dump({"seed":F,"representatives":R,"edges":edges},f,separators=(",",":"))
print("certificate",len(edges),"edges",time.perf_counter()-t)
