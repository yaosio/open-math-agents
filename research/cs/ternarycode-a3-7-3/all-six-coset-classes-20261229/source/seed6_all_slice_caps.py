"""Exact maximum code in all 4/5-coordinate restricted slices; exploit
translation by image of retained parity-check submatrix to quotient fixed values."""
from itertools import product,combinations
from collections import Counter
from coset_five_normalization import P,base
import json,time
J=json.load(open('/tmp/a373-coset-five-normalization.json'))
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
def maxclique(V):
 n=len(V);adj=[sum(1<<j for j,y in enumerate(V) if i!=j and hd(x,y)>=3) for i,x in enumerate(V)]
 best=[];nodes=0
 def dfs(P,Q):
  nonlocal best,nodes;nodes+=1
  if len(Q)+P.bit_count()<=len(best):return
  if not P:best=Q;return
  vals=[];col=[];q=P;c=0
  while q:
   c+=1;z=q
   while z:
    b=z&-z;i=b.bit_length()-1;z^=b;q^=b;z&=~adj[i];vals.append(i);col.append(c)
  for i,k in zip(vals[::-1],col[::-1]):
   if len(Q)+k<=len(best):return
   dfs(P&adj[i],Q+[i]);P&=~(1<<i)
 dfs((1<<n)-1,[])
 S=[V[i] for i in best];assert all(hd(a,b)>=3 for a,b in combinations(S,2))
 return len(S),nodes,S
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def syndrome(w,H):return tuple(sum(a*b[j] for a,b in zip(w,H))%3 for j in range(3))

R=json.load(open('/tmp/a373-seed6-all-supports.json'));H=list(zip(*[tuple(map(int,w)) for w in ['1010212','0110001','0001110']]))
out=[];t=time.monotonic()
# All 5-coordinate submatrices full rank; retain order and cache syndromes
F=list(product(range(3),repeat=5));G5=[]
for cc in combinations(range(7),5):
 G=[H[j] for j in cc];sy=[syndrome(w,G) for w in F];assert len(set(sy))==27;G5.append((cc,sy))
F4=list(product(range(3),repeat=4));C3=list(product(range(3),repeat=3));G4=[]
for cc in combinations(range(7),4):
 G=[H[j] for j in cc];B=[H[j] for j in range(7) if j not in cc];sy=[syndrome(w,G) for w in F4];image=set(sy);shifts=Counter(min(add(syndrome(w,B),u) for u in image) for w in C3);G4.append((cc,sy,shifts))
for r in R:
 if r['kind']!='live':continue
 T=set(map(tuple,r['T']));best=999;bc=None;proof=None
 for cc,sy in G5:
  V=[w for w,x in zip(F,sy) if x in T];assert len(V)==54
  a,n,Q=maxclique(V);total=9*a
  if total<best:best=total;bc=cc;proof=dict(k=5,cap=a,nodes=n,witness=Q)
  if best<=99:break
 if best>99:
  for cc,sy,shifts in G4:
   v=[];total=0
   for d,m in shifts.items():
    V=[w for w,x in zip(F4,sy) if add(x,d) in T];a,n,Q=maxclique(V);total+=m*a;v.append(dict(shift=d,mult=m,cap=a,nodes=n,witness=Q))
   if total<best:best=total;bc=cc;proof=dict(k=4,classes=v)
   if best<=99:break
 out.append(dict(mask=r['mask'],T=r['T'],best=best,coords=bc,proof=proof,excluded=best<100))
 print(r['mask'],'best',best,'coords',bc,'excluded',best<100,'seconds',time.monotonic()-t,flush=True)
 json.dump(out,open('/tmp/a373-seed6-all-slice-caps.json','w'))
print('live',len(out),'excluded',sum(x['excluded'] for x in out),'secs',time.monotonic()-t)
