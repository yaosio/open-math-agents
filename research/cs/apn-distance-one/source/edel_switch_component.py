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
t=time.perf_counter()
seed=canonical(F);todo=[seed];seen={seed};edges=0;i=0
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
   if H not in seen:
    seen.add(H);todo.append(H)
 if i%10==0 or i==len(todo):print("processed",i,"discovered",len(todo),"nontrivial edges",edges,"seconds",time.perf_counter()-t,flush=True)
 if len(todo)>1000 or time.perf_counter()-t>100:
  print("CAP, not a closure");break
else:
 print("EXACT CLOSED COMPONENT",len(todo),"representatives",edges,"edges")
 print("All maps have odd excludes")
with open("apn-distance-one/switch_component.json","w") as f:json.dump({"closed":i==len(todo),"processed":i,"edges":edges,"representatives":todo},f)
