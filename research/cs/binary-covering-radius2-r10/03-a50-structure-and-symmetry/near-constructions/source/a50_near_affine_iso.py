"""Exact affine isomorphism of two 50-point near bases; preserves full difference spectrum."""
import json,collections,sys,time
A=json.load(open(sys.argv[1]));B=json.load(open(sys.argv[2]))
if len(A)==49:A=[0]+A
if len(B)==49:B=[0]+B
assert len(A)==len(B)==50 and len(set(A))==len(set(B))==50
def counts(A):
 c=[0]*1024
 for i,x in enumerate(A):
  for y in A[:i]:c[x^y]+=1
 return c
C=counts(A);D=counts(B)
if collections.Counter(C)!=collections.Counter(D):print('not equivalent: spectrum');sys.exit()
# Joint color refinement: each point gets multiset of (edge color,neighbor color).
ca=[0]*50;cb=[0]*50
for _ in range(50):
 def ref(X,Q,c):
  return [(c[i],tuple(sorted(collections.Counter((Q[x^y],c[j]) for j,y in enumerate(X) if i!=j).items()))) for i,x in enumerate(X)]
 x=ref(A,C,ca);y=ref(B,D,cb);labels={z:i for i,z in enumerate(sorted(set(x+y)))}
 a=[labels[z] for z in x];b=[labels[z] for z in y]
 if collections.Counter(a)!=collections.Counter(b):print('not equivalent: refinement');sys.exit()
 if a==ca and b==cb:break
 ca,cb=a,b
print('color classes',collections.Counter(ca),flush=True)
freq=collections.Counter(ca);i0=min(range(50),key=lambda i:freq[ca[i]])
nodes=0
F=[-1]*1024;G=[-1]*1024
def search(span,img,depth):
 global nodes
 nodes+=1
 if depth==10:return span,img
 # Choose a coset with many points, then rare point color.
 cand=[(sum(F[x^y]>=0 for y in AA),-freq[c],x) for x,c in AA.items() if F[x]<0]
 _,_,x=max(cand)
 for y,c in BB.items():
  if c!=AA[x] or G[y]>=0:continue
  ok=True
  for u,v in zip(span,img):
   xx=u^x;yy=v^y
   if C[xx]!=D[yy] or AA.get(xx)!=BB.get(yy):ok=False;break
  if not ok:continue
  sx=[u^x for u in span];sy=[v^y for v in img]
  for u,v in zip(sx,sy):F[u]=v;G[v]=u
  z=search(span+sx,img+sy,depth+1)
  if z:return z
  for u,v in zip(sx,sy):F[u]=-1;G[v]=-1
 return None
start=time.monotonic()
for j0 in range(50):
 if cb[j0]!=ca[i0]:continue
 AA={x^A[i0]:c for x,c in zip(A,ca)};BB={x^B[j0]:c for x,c in zip(B,cb)}
 F[0]=G[0]=0
 z=search([0],[0],0)
 if z:
  s,t=z;M=dict(zip(s,t));assert {M[x^A[i0]]^B[j0] for x in A}==set(B)
  matrix=[M[1<<i] for i in range(10)];offset=M[A[i0]]^B[j0]
  def apply(x):
   y=offset
   for k,v in enumerate(matrix):
    if x>>k&1:y^=v
   return y
  assert {apply(x) for x in A}==set(B)
  print('EQUIVALENT',matrix,'offset',offset,'nodes',nodes,'seconds',time.monotonic()-start);break
else:print('NOT EQUIVALENT',nodes,'seconds',time.monotonic()-start)
