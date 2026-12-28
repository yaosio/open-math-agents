# Standalone checker: standard library only, no nauty or canonicalization.
# Verify all cosets of all valid switches are represented, and each
# transition stays in the finite listed component up to explicit EA witness.
import json,sys,time
D=json.load(open(sys.argv[1] if len(sys.argv)>1 else "apn-distance-one/edel_switch_certificate.json"))
R=D["representatives"];q=64
assert len(R)==12 and all(len(F)==q and all(0<=v<q for v in F) for F in R)
def low_reduce(v,B):
 while v:
  i=(v&-v).bit_length()-1
  if i not in B:break
  v^=B[i]
 return v
def basis(A):
 B={}
 for v in A:
  r=low_reduce(v,B)
  if r:B[(r&-r).bit_length()-1]=r
 return B
def mask(f):return sum(1<<x for x in range(q) if f(x))
affine=[(1<<q)-1]+[mask(lambda x:(x>>i)&1) for i in range(6)]
def rows(F):return affine+[mask(lambda x:(F[x]>>i)&1) for i in range(6)]
def ea(H,G,v):
 assert len(v)==7 and all(0<=x<q for x in v)
 phi=[v[0]]*q
 for x in range(q):
  for i in range(6):
   if x>>i&1:phi[x]^=v[i+1]^v[0]
 assert len(set(phi))==q
 B=basis(rows(H));C=rows([G[x] for x in phi])
 assert len(B)==13 and len(basis(C))==13
 assert not any(low_reduce(r,B) for r in C)
ea(D["seed"],R[0],[0,1,2,4,8,16,32])
# Independently enumerate affine 2-planes via their direction planes and cosets.
planes=[]
for u in range(1,q):
 for v in range(u+1,q):
  if u^v<=v:continue
  for a in range(q):
   P=(a,a^u,a^v,a^u^v)
   if a!=min(P):continue
   planes.append((P,sum(1<<x for x in P)))
assert len(planes)==10416 and len({t[1] for t in planes})==10416
edges={}
for i,d,h,j,phi in D["edges"]:
 assert 0<=i<len(R) and 0<=j<len(R) and 0<d<q and 0<h<(1<<q)
 edges.setdefault((i,d),[]).append((h,j,phi))
t=time.perf_counter();total=0
for i,F in enumerate(R):
 # APN independently checked through difference-image sizes.
 assert all(len({F[x]^F[x^u] for x in range(q)})==q//2 for u in range(1,q))
 by_d=[[] for _ in range(q)];cnt=[[0]*q for _ in range(q)]
 for P,p in planes:
  d=0
  for x in P:d^=F[x]
  assert d
  by_d[d].append(p)
  for x in P:cnt[x][d]+=1
 assert all(cnt[a][d]%2==1 for a in range(q) for d in range(1,q))
 for d in range(1,q):
  B=basis(by_d[d]);triv=affine+[mask(lambda x:(b&F[x]).bit_count()%2)
                            for b in range(1,q) if (b&d).bit_count()%2==0]
  T=basis(triv);assert len(T)==12
  assert all((p&h).bit_count()%2==0 for p in B.values() for h in T.values())
  expected=(1<<(q-len(B)-len(T)))-1
  records=edges.get((i,d),[])
  assert len(records)==expected
  cosets=set()
  for h,j,phi in records:
   assert all((h&p).bit_count()%2==0 for p in B.values())
   r=low_reduce(h,T);assert r and r not in cosets;cosets.add(r)
   H=[F[x]^(d if h>>x&1 else 0) for x in range(q)]
   ea(H,R[j],phi)
  total+=len(records)
 print(i+1,"closed transitions",total,flush=True)
assert total==len(D["edges"])==1231
print("VERIFIED: entire switching-connected component (up to EA) covered by 12 representatives; all odd. Seconds:",time.perf_counter()-t)
