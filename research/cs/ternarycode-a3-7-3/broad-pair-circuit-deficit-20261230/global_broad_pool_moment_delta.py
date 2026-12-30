"""Lift previously proved unrestricted size100 conditions into the
small literal union matching-circuit model. Reuse exact four-coordinate
thresholds and hierarchical marginals; no guessed parent/anchor.
X can be signed (unblocked parent word is -Z). All moment arithmetic
matches the earlier audited global hierarchy encoder."""
import sys,json,itertools as I,collections
from math import comb
from cnf_counter import CNF
from binary_count import full,xor2,and2,ge,le
from global_unrestricted_anticode_conditional_dual import W
base,mp,out=sys.argv[1:4]
X={int(w):v for w,v in json.load(open(mp))['X'].items()}
with open(base) as f:_,_,nv,nc=f.readline().split()
nv,nc=int(nv),int(nc);C=CNF(nv)
def wsum(terms):
 B=[[]]
 for x,w in terms:
  assert w>=0;i=0
  while w:
   if i>=len(B):B.append([])
   if w&1:B[i].append(x)
   w>>=1;i+=1
 i=0
 while i<len(B):
  while len(B[i])>2:
   a,b,c=B[i][-3:];B[i][-3:]=[];s,z=full(C,a,b,c);B[i].append(s)
   if i+1==len(B):B.append([])
   B[i+1].append(z)
  i+=1
 out=[];carry=None
 for row in B:
  rr=list(row)+([carry] if carry is not None else [])
  if len(rr)==3:s,carry=full(C,*rr)
  elif len(rr)==2:s=xor2(C,*rr);carry=and2(C,*rr)
  elif len(rr)==1:s=rr[0];carry=None
  else:s=-C.true;carry=None
  out.append(s)
 if carry is not None:out.append(carry)
 return out
occ={};B={};terms=[]
for coords in I.combinations(range(7),4):
 group=collections.defaultdict(list)
 for w,x in X.items():group[tuple(W[w][j] for j in coords)].append(x)
 for key,q in group.items():
  cap=3;u=[C.count(q,j) for j in range(1,min(len(q),cap+1)+1)]
  if len(u)>cap:C.add(-u.pop())
  occ[coords,key]=u;terms.extend((v,k) for k,v in enumerate(u) if k)
B[4]=wsum(terms);print('B4 vars',C.n-nv,'clauses',len(C.C),flush=True)
high=[]
for k in (3,2,1):
 terms=[];cap={3:8,2:18,1:38}[k]
 for coords in I.combinations(range(7),k):
  d=next(j for j in range(7) if j not in coords);cc=tuple(sorted(coords+(d,)));i=cc.index(d);six=[]
  for key in I.product(range(3),repeat=k):
   parts=[occ.get((cc,key[:i]+(v,)+key[i:]),[]) for v in range(3)]
   u=C.merge_unary(C.merge_unary(parts[0],parts[1],cap+1),parts[2],cap+1)
   if len(u)>cap:C.add(-u.pop())
   occ[coords,key]=u;terms.extend((v,t) for t,v in enumerate(u) if t)
   if k==3:
    if len(u)>=5:high.append(u[4])
    if len(u)>=6:six.append(u[5])
   if k==1:C.add(u[25] if len(u)>=26 else -C.true)
  if k==3:C.atmost(six,10)
 B[k]=wsum(terms);print('B'+str(k),'vars',C.n-nv,'clauses',len(C.C),flush=True)
C.add(*high)
E={3:[0,0,0,0,1],4:[0,0,0,1,-4],5:[0,0,1,-3,6],6:[0,1,-2,3,-4],7:[4950,-1,1,-1,1]}
def add(a,b):return [x+y for x,y in zip(a,b)]
def mul(k,a):return [k*x for x in a]
K=lambda k,d:sum((-1)**i*2**(k-i)*comb(d,i)*comb(7-d,k-i) for i in range(k+1))
S={}
for k in range(1,8):
 s=[99*K(k,0),0,0,0,0]
 for d in range(3,8):s=add(s,mul(2*K(k,d),E[d]))
 S[k]=s
cache={}
def expression(a):
 key=tuple(a)
 if key in cache:return cache[key]
 c=a[0];terms=[]
 for i,w in enumerate(a[1:],1):
  if w<0:c+=w*((1<<len(B[i]))-1)
  for j,v in enumerate(B[i]):
   if w:terms.append((v if w>0 else -v,abs(w)<<j))
 b=wsum(terms);cache[key]=(b,c);return b,c
def lower(a,k,guard=None):
 b,c=expression(a);start=len(C.C);bound=k-c
 if bound>(1<<len(b))-1:C.add(-C.true)
 else:ge(C,b,bound)
 if guard is not None:
  for j in range(start,len(C.C)):C.C[j]=(-guard,)+C.C[j]
def upper(a,k,guard=None):
 b,c=expression(a);start=len(C.C);bound=k-c
 if bound<0:C.add(-C.true)
 else:le(C,b,bound)
 if guard is not None:
  for j in range(start,len(C.C)):C.C[j]=(-guard,)+C.C[j]
for d,l,h in ((3,775,1147),(4,1260,1752),(5,481,1411),(6,959,1770),(7,46,347)):
 lower(E[d],l);upper(E[d],h)
for k in range(1,8):lower(S[k],0)
lower(add(S[2],S[3]),180);lower([0,0,0,1,0],4830)
flag=C.var();upper(S[6],0,flag);lower(S[6],576,-flag)
# One projection's exact high-fiber shell bounds, choose greatest
# number of possible high cells; choice affects strength only.
T=max(I.combinations(range(7),3),key=lambda T:sum(len(occ[T,q])>=5 for q in I.product(range(3),repeat=3)))
for q in I.product(range(3),repeat=3):
 u=occ[T,q]
 if len(u)<5:continue
 H=[[]]
 a=[]
 for r in I.product(range(3),repeat=3):
  if sum(x!=y for x,y in zip(q,r))==1:a+=occ[T,r]
 for t,cap in ((5,27),(6,23),(7,12),(8,6)):
  if len(u)>=t:
   C.add(-u[t-1],-C.count(a,cap+1))
print('moment delta total',C.n-nv,'vars',len(C.C),'clauses','shell projection',T,flush=True)
with open(base) as f,open(out,'w') as o:
 next(f);print('p cnf',C.n,nc+len(C.C),file=o)
 for l in f:o.write(l)
 for c in C.C:print(*c,0,file=o)
